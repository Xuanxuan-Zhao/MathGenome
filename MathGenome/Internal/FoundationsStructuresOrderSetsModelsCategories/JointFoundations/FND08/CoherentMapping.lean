import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanComparison
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentMapping
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.WideModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.ModelHomotopies
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.WideKan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CoherentLifts
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_04

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.Models
open Specs.JointFoundations.FND08.Mapping
noncomputable section
namespace MappingProof
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (K : SSet.{u})

def mul (a b c : Bool) : arrowHom K b c ⊗ arrowHom K a b ⟶ arrowHom K a c := by
  cases a <;> cases b <;> cases c
  · exact snd _ _
  · exact fst _ _
  · exact ⟨fun _ => TypeCat.ofHom fun x => PEmpty.elim x.1, by intros; ext x; exact PEmpty.elim x.1⟩
  · exact snd _ _
  · exact snd _ _
  · exact ⟨fun _ => TypeCat.ofHom fun x => PEmpty.elim x.2, by intros; ext x; exact PEmpty.elim x.2⟩
  · exact fst _ _
  · exact snd _ _

@[instance_reducible] def arrows : SimplicialCategory.{u} Bool where
  Hom := arrowHom K
  id a := by cases a <;> exact 𝟙 _
  comp := mul K
  left_unit a b := by cases a <;> cases b <;> rfl
  right_unit a b := by cases a <;> cases b <;> rfl
  assoc a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> first
      | rfl
      | (apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
         first
         | exact PEmpty.elim x.1
         | exact PEmpty.elim x.2.1)

lemma localKan [KanComplex K] : @LocallyKan Bool (arrows K) := by
  have t : KanComplex (𝟙_ SSet.{u}) := by
    apply KanComplex.iff.mpr
    intro m i s _
    exact ⟨isTerminalTensorUnit.from _, fun _ _ => Subsingleton.elim _ _⟩
  intro a b
  cases a <;> cases b
  · exact t
  · exact ‹KanComplex K›
  · apply KanComplex.iff.mpr
    intro n i f _
    obtain ⟨j,h⟩ := exists_ne i
    exact PEmpty.elim (yonedaEquiv (f j h))
  · exact t

lemma rightIso (A : Type v) [S : SimplicialCategory.{max u v} A] (a b : A) :
    ∃ e : PQ.R a b ≅ (R PQ.Q).obj (S.Hom a b),
      ∀ n z g, (e.hom.app (op n) z).down = g ↔ PQ.Matches (n := n) z g := by
  obtain ⟨E,h,k⟩ := JointFoundations.FND08.PQ.Identification A a b
  let e := NatIso.ofComponents (F := PQ.R a b) (G := (R PQ.Q).obj (S.Hom a b))
    (fun n => Equiv.toIso ((E n.unop).trans Equiv.ulift.symm)) (by
      intro n m f
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg ULift.up (k f.unop x))
  exact ⟨e,h⟩

lemma wideIso (A : Type v) [S : SimplicialCategory.{max u v} A] (a b : A) :
    ∃ e : Wide.M a b ≅ (R Wide.W).obj (S.Hom a b),
      ∀ n z g, (e.hom.app (op n) z).down = g ↔ Wide.Matches (n := n) z g := by
  obtain ⟨E,h,k⟩ := JointFoundations.FND08.Wide.Identification A a b
  let e := NatIso.ofComponents (F := Wide.M a b) (G := (R Wide.W).obj (S.Hom a b))
    (fun n => Equiv.toIso ((E n.unop).trans Equiv.ulift.symm)) (by
      intro n m f
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg ULift.up (k f.unop x))
  exact ⟨e,h⟩

end MappingProof
open MappingProof
universe u v
theorem JointFoundations.FND08.Mapping.twoObjects :
    Specs.JointFoundations.FND08.Mapping.twoObjects.{u} := by
  intro K h
  let := arrows K
  obtain ⟨e,he⟩ := MappingProof.rightIso.{u,0} Bool false true
  obtain ⟨d,hd⟩ := wideIso.{u,0} Bool false true
  refine ⟨arrows K,rfl,localKan K,e,d,?_,?_⟩
  · intro n z
    exact (he n z _).mp (Category.comp_id _).symm
  · intro n z
    exact (hd n z _).mp (Category.comp_id _).symm

namespace MappingProof
open JointFoundations.FND08.Models.Prism (pointEq paths pt pt_pre pt_inj)
open JointFoundations.FND08.Models.FiniteProof (Contracts sandwich)
open JointFoundations.FND08.KanProof
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Diagram.{u}} {q : C ⟶ SSet.stdSimplex} {K X Y : SSet.{u}}

lemma transport (e : X ≅ Y) [KanComplex X] : KanComplex Y := by
  apply KanComplex.iff.mpr
  intro n i f h
  obtain ⟨g,hg⟩ := KanComplex.hornFilling (h.desc ≫ e.inv)
  refine ⟨g ≫ e.hom,fun j hj => ?_⟩
  rw [← Category.assoc]
  have H := congrArg (fun k => horn.ι i j hj ≫ k) hg
  simpa using congrArg (fun k => k ≫ e.hom) H.symm

lemma bothKan (K : SSet.{u}) [KanComplex K] :
    KanComplex ((R PQ.Q).obj K) ∧ KanComplex ((R Wide.W).obj K) := by
  let := arrows K
  have : Quasicategory (CoherentNerve Bool) :=
    JointFoundations.FND08.coherentQuasicategory Bool (localKan K)
  have : KanComplex (PQ.R false true) := JointFoundations.FND08.mapR_kan _ _
  have : KanComplex (Wide.M false true) := JointFoundations.FND08.wideKan _ _
  exact ⟨transport (rightIso.{u,0} Bool false true).choose,
    transport (wideIso.{u,0} Bool false true).choose⟩

lemma formula (hc : Comparison q) {n : SimplexCategory} (x : K.obj (op n)) :
    ((Mapping.compare q K).app (op n) x).down = q.app n ≫ yonedaEquiv.symm x := by
  refine (congrArg ULift.down (Presheaf.uliftYonedaAdjunction_homEquiv_app.{0}
    (SSet.stdSimplex.{u}.leftKanExtension C) (SSet.stdSimplex.{u}.leftKanExtensionUnit C) ((projection q).app K) x)).trans ?_
  change (unit C).app n ≫ (L C).map (yonedaEquiv.symm x) ≫ (projection q).app K = _
  rw [(projection q).naturality, ← Category.assoc, hc.2.2.2.2.1]
  rfl

/-- Evaluation at the unique model vertex in degree zero inverts the comparison.
Contractibility in degree one makes that inverse well-defined on components. -/
lemma components (hc : Comparison q) (ht : Contracts (C.obj ⦋1⦌)) (K : SSet.{u}) :
    Function.Bijective (mapπ₀ (Mapping.compare q K)) := by
  have : IsIso (unit C) := hc.2.2.1
  have : IsIso ((projection q).app Δ[0]) := hc.2.2.2.2.2
  have : IsIso (q.app ⦋0⦌) := by rw [← hc.2.2.2.2.1]; infer_instance
  let p := Mapping.compare q K
  let z := yonedaEquiv (inv (q.app ⦋0⦌))
  let r : ((R C).obj K) _⦋0⦌ → K _⦋0⦌ := fun x => x.down.app _ z
  have lr (x : K _⦋0⦌) : r (p.app _ x) = x := by
    unfold r p
    rw [formula hc]
    unfold z
    erw [← SSet.yonedaEquiv_comp (inv (q.app ⦋0⦌)) (q.app ⦋0⦌ ≫ yonedaEquiv.symm x),IsIso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  have rl (x : ((R C).obj K) _⦋0⦌) : p.app _ (r x) = x := by
    apply ULift.ext
    unfold p r z
    erw [formula hc, ← SSet.yonedaEquiv_comp (inv (q.app ⦋0⦌)) x.down,Equiv.symm_apply_apply,IsIso.hom_inv_id_assoc]
  constructor
  · intro a b h
    obtain ⟨x,rfl⟩ := π₀.mk_surjective a
    obtain ⟨y,rfl⟩ := π₀.mk_surjective b
    rw [mapπ₀_mk,mapπ₀_mk,π₀.mk_eq_mk_iff] at h
    suffices ∀ a b, Relation.EqvGen (fun a b => Nonempty (Edge (X := (R C).obj K) a b)) a b →
        π₀.mk (r a) = π₀.mk (r b) by simpa only [lr] using this (p.app _ x) (p.app _ y) h
    intro a b e
    induction e with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
    | rel a b d =>
      obtain ⟨w,hw⟩ := ht
      let f := d.some.edge.down
      have e (t : (C.obj ⦋1⦌) _⦋0⦌) : π₀.mk (f.app _ t) = π₀.mk (f.app _ w) := by
        simpa using pointEq (sandwich hw (𝟙 _) f) t
      refine (congrArg (π₀.mk ∘ r) d.some.src_eq.symm).trans (Eq.trans ?_ (congrArg (π₀.mk ∘ r) d.some.tgt_eq))
      exact (e ((C.map (SimplexCategory.δ (1 : Fin 2))).app _ z)).trans
        (e ((C.map (SimplexCategory.δ (0 : Fin 2))).app _ z)).symm
  · intro a
    obtain ⟨x,rfl⟩ := π₀.mk_surjective a
    exact ⟨π₀.mk (r x),congrArg π₀.mk (rl x)⟩

variable {P A T : SSet.{u}} {i : A ⟶ T} {k : K _⦋0⦌}
    {l : P ⟶ Δ[0]} {r : P ⟶ (ihom T).obj K}

lemma liftMap (pb : IsPullback l r (constantPoint A k) ((pre i).app K))
    (x : P _⦋0⦌) : ∃ f : T ⟶ K, i ≫ f = SSet.const k ∧ r.app _ x = encode f := by
  refine ⟨decode (r.app _ x),?_,(encode_decode _).symm⟩
  apply pt_inj
  rw [pt_pre]
  have h : pt (decode (r.app _ x)) = SSet.yonedaEquiv.symm x ≫ r := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    exact encode_decode _
  rw [h,Category.assoc,← pb.w,← Category.assoc,
    stdSimplex.ext₀ (f := SSet.yonedaEquiv.symm x ≫ l) (g := 𝟙 Δ[0]),Category.id_comp]
  rfl

lemma liftPoint (pb : IsPullback l r (constantPoint A k) ((pre i).app K))
    (f : T ⟶ K) (h : i ≫ f = SSet.const k) :
    ∃ x : P _⦋0⦌, r.app _ x = encode f := by
  have w : 𝟙 Δ[0] ≫ constantPoint A k = pt f ≫ (pre i).app K := by
    rw [Category.id_comp,← pt_pre,h]
    rfl
  refine ⟨SSet.yonedaEquiv (pb.lift _ _ w),?_⟩
  rw [← SSet.yonedaEquiv_comp,pb.lift_snd]
  rfl

lemma pathMap (pb : IsPullback l r (constantPoint A k) ((pre i).app K))
    [KanComplex P] {x y : P _⦋0⦌} (h : π₀.mk x = π₀.mk y)
    {f g : T ⟶ K} (a : r.app _ x = encode f) (b : r.app _ y = encode g) :
    ∃ H : T ⊗ Δ[1] ⟶ K, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ i ▷ Δ[1] ≫ H = SSet.const k := by
  let d := (paths h).some.map r
  let u := SSet.yonedaEquiv.symm d.edge
  refine ⟨uncurry u,?_,?_,?_⟩
  · have e : stdSimplex.δ (1 : Fin 2) ≫ u = pt f := by
      unfold u
      rw [stdSimplex.δ_comp_yonedaEquiv_symm,d.src_eq,a]
      exact Equiv.symm_apply_apply _ _
    have e₀ : sectionZero T ≫ T ◁ stdSimplex.δ (1 : Fin 2) = ι₀ := by ext n x <;> rfl
    rw [← e₀,Category.assoc,← uncurry_natural_left,e,pt,uncurry_curry]
    rfl
  · have e : stdSimplex.δ (0 : Fin 2) ≫ u = pt g := by
      unfold u
      rw [stdSimplex.δ_comp_yonedaEquiv_symm,d.tgt_eq,b]
      exact Equiv.symm_apply_apply _ _
    have e₁ : sectionZero T ≫ T ◁ stdSimplex.δ (0 : Fin 2) = ι₁ := by ext n x <;> rfl
    rw [← e₁,Category.assoc,← uncurry_natural_left,e,pt,uncurry_curry]
    rfl
  · have e : u = SSet.yonedaEquiv.symm (paths h).some.edge ≫ r :=
      (SSet.yonedaEquiv_symm_comp _ _).symm
    rw [← uncurry_pre_app,e,Category.assoc,← pb.w,← Category.assoc,
      uncurry_natural_left,constantPoint,uncurry_curry,SSet.comp_const]

lemma adjPost (q : C ⟶ SSet.stdSimplex) (f : T ⟶ K) :
    (adj C).homEquiv T K ((projection q).app T ≫ f) = f ≫ Mapping.compare q K := by
  unfold Mapping.compare
  rw [← Adjunction.homEquiv_naturality_left,(projection q).naturality]
  rfl

/-- Mark the entire boundary. The prism classification computes the equivalence
relation on representatives of the quotient sphere. -/
lemma prismClasses (q : C ⟶ SSet.stdSimplex) (hp : PrismComparison C)
    [KanComplex K] (v : K _⦋0⦌) (n : ℕ)
    {E : SSet.{u}} {a : E ⟶ Δ[0]} {b : E ⟶ (ihom ((L C).obj Δ[n+1])).obj K}
    (h : IsPullback a b (constantPoint ((L C).obj ∂Δ[n+1]) v)
      ((pre ((L C).map (BoundaryInclusion (n+1)))).app K)) :
    let w := (Mapping.compare q K).app _ v
    ∃ e : BasedRepresentative w n ≃ E _⦋0⦌,
      (∀ f, b.app _ (e f) = encode (((adj C).homEquiv _ _).symm f.val)) ∧
      ∀ f g, π₀.mk (e f) = π₀.mk (e g) ↔ basedClass w f = basedClass w g := by
  intro w
  let i := BoundaryInclusion.{u} (n+1)
  let V : (L C).obj ∂Δ[n+1] ⟶ K := SSet.const v
  have W : (adj C).homEquiv _ _ V = SSet.const w := by
    simpa only [SSet.comp_const,SSet.const_comp] using
      adjPost q (SSet.const (X := ∂Δ[n+1]) v)
  have hd := IsPullback.of_hasPullback (pt ((L C).map (fst _ Δ[1]) ≫ V))
    ((pre ((L C).map (i ▷ Δ[1]))).app K)
  obtain ⟨_,_,_,_,_,_,_,_,e,he,hc⟩ := hp (adj C) i V _ _ _ _ h hd
  let j : BasedRepresentative w n ≃ {f : Δ[n+1] ⟶ (R C).obj K // i ≫ f =
      (adj C).homEquiv _ _ V} :=
    ⟨fun f => ⟨f.val,f.property.trans W.symm⟩,fun f => ⟨f.val,f.property.trans W⟩,
      fun _ => rfl,fun _ => rfl⟩
  refine ⟨j.trans e,fun f => he (j f),?_⟩
  intro f g
  rw [JointFoundations.FND08.basedClass_eq_iff]
  have step (x y : BasedRepresentative w n) :
      π₀.mk (e (j x)) = π₀.mk (e (j y)) ↔ JointFoundations.FND08.BasedElementaryHomotopy w x y := by
    simp only [hc,W]
    change _ ↔ ∃ H : Δ[n+1] ⊗ Δ[1] ⟶ (R C).obj K, ι₀ ≫ H = x.val ∧
      ι₁ ≫ H = y.val ∧ i ▷ Δ[1] ≫ H = fst _ _ ≫ BoundaryInclusion (n+1) ≫ x.val
    rw [x.property]
    rfl
  constructor
  · exact fun h => .rel _ _ ((step _ _).mp h)
  · intro hfg
    induction hfg with
    | refl => rfl
    | rel x y hxy => exact (step _ _).mpr hxy
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ k l => exact k.trans l

lemma pbInj (pb : IsPullback l r (constantPoint A k) ((pre i).app K)) :
    Function.Injective (r.app (op ⦋0⦌)) := by
  intro x y h
  apply SSet.yonedaEquiv.symm.injective
  apply pb.hom_ext stdSimplex.ext₀
  rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,h]

open JointFoundations.FND08 (basedClass_eq_iff basedClass_surjective basedMap_class)
set_option maxHeartbeats 800000 in
lemma positive (hf : FiniteComparison q) (hp : PrismComparison C)
    [KanComplex K] (n : ℕ) (v : K _⦋0⦌) :
    Function.Bijective (basedMap v (Mapping.compare q K) rfl (n+1)) := by
  let i := BoundaryInclusion.{u} (n+1)
  let p := Mapping.compare q K
  let w := p.app _ v
  have h := IsPullback.of_hasPullback (constantPoint _ v) ((pre i).app K)
  have h' := IsPullback.of_hasPullback (constantPoint _ v) ((pre ((L C).map i)).app K)
  obtain ⟨m,_,hm,hm'⟩ := (hf Δ[n+1] K).2 i v _ _ _ _ h h'
  have kan := hm'.1
  have bij := JointFoundations.FND08.TestProof.bij hm'.2.2.1
  obtain ⟨e,he,hc⟩ := prismClasses q hp v n h'
  have square (f : BasedRepresentative v n) (x) (hx : (pullback.snd (constantPoint _ v) ((pre i).app K)
      ).app _ x = encode f.val) :
      m.app _ x = e (postRepresentative v p rfl f) := by
    apply pbInj h'
    rw [he]
    change (m ≫ pullback.snd _ _).app _ x =
      encode (((adj C).homEquiv _ _).symm (f.val ≫ Mapping.compare q K))
    rw [hm,NatTrans.comp_app,ConcreteCategory.comp_apply,hx,← adjPost,Equiv.symm_apply_apply]
    exact (encode_pre _ _).symm
  constructor
  · intro a b H
    obtain ⟨f,rfl⟩ := basedClass_surjective v n a
    obtain ⟨g,rfl⟩ := basedClass_surjective v n b
    have H := (hc _ _).mpr ((basedMap_class v p rfl f).symm.trans (H.trans (basedMap_class v p rfl g)))
    obtain ⟨x,hx⟩ := liftPoint h f.val f.property
    obtain ⟨y,hy⟩ := liftPoint h g.val g.property
    erw [← square f x hx,← square g y hy] at H
    obtain ⟨u,s,t,d⟩ := pathMap h (bij.1 (a₁ := π₀.mk x) (a₂ := π₀.mk y) H) hx hy
    apply (basedClass_eq_iff v f g).mpr
    refine .rel _ _ ⟨u,s,t,?_⟩
    change i ▷ Δ[1] ≫ u = fst _ _ ≫ BoundaryInclusion (n+1) ≫ f.val
    rw [d,f.property,SSet.comp_const]
  · intro a
    obtain ⟨g,rfl⟩ := basedClass_surjective w n a
    obtain ⟨b,hb⟩ := bij.2 (π₀.mk (e g))
    obtain ⟨x,rfl⟩ := π₀.mk_surjective b
    obtain ⟨f,hf,hx⟩ := liftMap h x
    refine ⟨basedClass v ⟨f,hf⟩,?_⟩
    refine (basedMap_class v p rfl ⟨f,hf⟩).trans ((hc _ _).mp ?_)
    rw [← square ⟨f,hf⟩ x hx]
    exact hb

open JointFoundations.FND08 (kanWeakCriterion weakTwoOfThree homotopyEquivalenceWeak)
open JointFoundations.FND08.Models (modelAdjunction modelHomotopies finiteModels)
lemma ofWeak [KanComplex X] [KanComplex Y] {f : X ⟶ Y}
    (h : WeakHomotopyEquivalence f) : tests f := by
  obtain ⟨a,b⟩ := (kanWeakCriterion f inferInstance inferInstance).mp h
  exact ⟨inferInstance,a,b,h⟩

lemma model [KanComplex K] (hc : Comparison q) (ht : Contracts (C.obj ⦋1⦌))
    (hf : FiniteComparison q) (hp : PrismComparison C) (h : KanComplex ((R C).obj K)) :
    tests (Mapping.compare q K) := by
  apply ofWeak
  exact (kanWeakCriterion _ inferInstance h).mpr ⟨components hc ht K,positive hf hp⟩

lemma factor (K : SSet.{u}) :
    Mapping.compare PQ.proj K ≫ pinch K = Mapping.compare (Wide.pinch ≫ PQ.proj) K := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply ULift.ext
  change Wide.pinch.app n.unop ≫ ((Mapping.compare PQ.proj K).app (op n.unop) x).down =
    ((Mapping.compare (Wide.pinch ≫ PQ.proj) K).app (op n.unop) x).down
  rw [formula modelAdjunction.1,formula modelAdjunction.2,NatTrans.comp_app,Category.assoc]

end MappingProof
namespace JointFoundations.FND08.Mapping
theorem models : Specs.JointFoundations.FND08.Mapping.models.{u} := by
  intro K h
  obtain ⟨a,b⟩ := bothKan K
  obtain ⟨H,l,r,_⟩ := JointFoundations.FND08.PQ.Contraction.{u} ⦋1⦌
  have x := model Models.modelAdjunction.1 ⟨_,.rel _ _ ⟨KanProof.makeHom H l r⟩⟩
    Models.finiteModels.1 Models.modelHomotopies.1 a
  have y := model Models.modelAdjunction.2 (JointFoundations.FND08.Wide.Contraction ⦋1⦌).2
    Models.finiteModels.2 Models.modelHomotopies.2 b
  refine ⟨x,y,ofWeak ?_,factor K⟩
  apply (weakTwoOfThree _ _).2.1 x.2.2.2
  rw [factor]
  exact y.2.2.2

theorem representatives : Specs.JointFoundations.FND08.Mapping.representatives.{u,v} := by
  refine ⟨PQ.Identification, Wide.Identification, PQ.Functorial, Wide.Functorial,
    Wide.Comparison, ?_⟩
  intro A S h a b
  have := h a b
  obtain ⟨x,y,z,e⟩ := models (S.Hom a b)
  exact ⟨x,z,e.symm ▸ y⟩
end JointFoundations.FND08.Mapping

namespace MappingProof
open JointFoundations.FND08 (kanWeakCriterion weakTwoOfThree homotopyEquivalenceWeak)
open JointFoundations.FND08.Models (modelAdjunction)
set_option backward.isDefEq.respectTransparency false
variable {A B : Type u} [S : SimplicialCategory.{u} A] [U : SimplicialCategory.{u} B]

def theta (a b : A) : S.Hom a b ⟶ PQ.R a b :=
  Mapping.compare PQ.proj _ ≫ (rightIso.{u,u} A a b).choose.inv

lemma theta_spec (a b : A) (n : SimplexCategory) (x : (S.Hom a b).obj (op n)) :
    PQ.Matches (n := n) ((theta a b).app _ x) (PQ.proj.app n ≫ yonedaEquiv.symm x) ∧
    Wide.Matches (n := n) (((theta a b) ≫ RightPinch _ _).app _ x)
      (Wide.pinch.app n ≫ PQ.proj.app n ≫ yonedaEquiv.symm x) := by
  suffices h : PQ.Matches (n := n) ((theta a b).app _ x)
      (PQ.proj.app n ≫ yonedaEquiv.symm x) from
    ⟨h,JointFoundations.FND08.Wide.Comparison _ _ h⟩
  apply ((rightIso.{u,u} A a b).choose_spec _ _ _).mp
  let e := (rightIso.{u,u} A a b).choose
  change ((theta a b ≫ e.hom).app _ x).down = _
  unfold theta
  rw [Category.assoc,show (rightIso.{u,u} A a b).choose = e from rfl,
    Iso.inv_hom_id,Category.comp_id]
  exact formula modelAdjunction.1 x

lemma theta_nat (F : SimplicialFunctor A B) (a b : A) (n : SimplexCategory)
    (x : (S.Hom a b).obj (op n)) :
    ((theta (F.obj a) (F.obj b)).app _ ((F.map a b).app _ x)).val =
      ((theta a b).app _ x).val ≫ CoherentNerveMap F ∧
    ((theta (F.obj a) (F.obj b) ≫ RightPinch _ _).app _ ((F.map a b).app _ x)).val =
      ((theta a b ≫ RightPinch _ _).app _ x).val ≫ CoherentNerveMap F := by
  obtain ⟨h,k⟩ := theta_spec a b n x
  obtain ⟨h',k'⟩ := theta_spec (F.obj a) (F.obj b) n ((F.map a b).app _ x)
  rw [← SSet.yonedaEquiv_symm_comp,← Category.assoc] at h'
  rw [← SSet.yonedaEquiv_symm_comp,← Category.assoc,← Category.assoc,Category.assoc (Wide.pinch.app n) (PQ.proj.app n)] at k'
  constructor
  · obtain ⟨E,d,_⟩ := JointFoundations.FND08.PQ.Identification B (F.obj a) (F.obj b)
    obtain ⟨z,hz,hd⟩ := JointFoundations.FND08.PQ.Functorial F _ _ h
    exact (congrArg Subtype.val ((E n).injective (((d _ _ _).mpr h').trans
      ((d _ _ _).mpr hd).symm))).trans hz
  · obtain ⟨E,d,_⟩ := JointFoundations.FND08.Wide.Identification B (F.obj a) (F.obj b)
    obtain ⟨z,hz,hd⟩ := JointFoundations.FND08.Wide.Functorial F _ _ k
    exact (congrArg Subtype.val ((E n).injective (((d _ _ _).mpr k').trans
      ((d _ _ _).mpr hd).symm))).trans hz

lemma theta_tests (h : LocallyKan A) (a b : A) :
    tests (theta a b) ∧ tests (RightPinch (PQ.vertex a) (PQ.vertex b)) ∧
      tests (theta a b ≫ RightPinch _ _) := by
  have := h a b
  have : Quasicategory (CoherentNerve A) := JointFoundations.FND08.coherentQuasicategory A h
  have : KanComplex (PQ.R a b) := JointFoundations.FND08.mapR_kan _ _
  have : KanComplex (Wide.M a b) := JointFoundations.FND08.wideKan _ _
  obtain ⟨x,y,_⟩ := JointFoundations.FND08.Mapping.models (S.Hom a b)
  have p : WeakHomotopyEquivalence (theta a b) :=
    (weakTwoOfThree _ _).1 x.2.2.2
      (homotopyEquivalenceWeak _ (JointFoundations.FND08.TestProof.iso
        (rightIso.{u,u} A a b).choose.symm))
  obtain ⟨e,d⟩ := wideIso.{u,u} A a b
  have w : (theta a b ≫ RightPinch _ _) ≫ e.hom =
      Mapping.compare (Wide.pinch ≫ PQ.proj) (S.Hom a b) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    apply ULift.ext
    change (e.hom.app (op n.unop) _).down =
      ((Mapping.compare (Wide.pinch ≫ PQ.proj) _).app (op n.unop) z).down
    rw [formula modelAdjunction.2,NatTrans.comp_app Wide.pinch PQ.proj,Category.assoc]
    exact (d _ _ _).mpr (theta_spec a b _ z).2
  have t := (weakTwoOfThree _ e.hom).2.2
    (homotopyEquivalenceWeak _ (JointFoundations.FND08.TestProof.iso e))
    (w.symm ▸ y.2.2.2)
  exact ⟨ofWeak p,ofWeak ((weakTwoOfThree _ _).2.1 p t),ofWeak t⟩
end MappingProof

theorem JointFoundations.FND08.Mapping.coherent :
    Specs.JointFoundations.FND08.Mapping.coherent.{u} :=
  ⟨@theta,@theta_spec,@theta_tests,fun {_ _} [_] [_] => theta_nat⟩

namespace MappingProof
set_option backward.isDefEq.respectTransparency false
variable {I : Type u} {X Y Z P Q : SSet.{u}}
abbrev D (I : Type u) : SSet.{u} := (Functor.const _).obj I
abbrev label (i : I) : Δ[0] ⟶ D I := SSet.const (Y := D I) i

lemma discreteEq {n : SimplexCategory} (f g : SSet.stdSimplex.obj n ⟶ D I)
    {T : SSet.{u}} (a : T ⟶ SSet.stdSimplex.obj n) {m : SimplexCategoryᵒᵖ}
    (x : T.obj m) (h : a ≫ f = a ≫ g) : f = g := by
  apply SSet.yonedaEquiv.injective
  have e (k : SSet.stdSimplex.obj n ⟶ D I) :
      (a ≫ k).app _ x = SSet.yonedaEquiv k := by
    change k.app _ (a.app _ x) = _
    let j := stdSimplex.objEquiv (a.app _ x)
    have t := ConcreteCategory.congr_hom (k.naturality j.op)
      (stdSimplex.objEquiv.symm (𝟙 n))
    change k.app m (stdSimplex.objEquiv.symm (j ≫ 𝟙 n)) = SSet.yonedaEquiv k at t
    rw [Category.comp_id] at t
    unfold j at t
    rwa [Equiv.symm_apply_apply] at t
  rw [← e f,← e g,h]

variable {i : I} {g : X ⟶ D I} {l : P ⟶ Δ[0]} {r : P ⟶ X}

lemma atLabel (h : IsPullback l r (label i) g) {n : SimplexCategoryᵒᵖ} (x : P.obj n) :
    g.app _ (r.app _ x) = i :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h.w.symm _) x

/-- Given a vertex in the fiber, replace simplices outside the fiber by that vertex.
The label is unchanged by simplex operators, so the replacement is simplicial. -/
lemma retract (h : IsPullback l r (label i) g) (v : P _⦋0⦌) :
    ∃ t : X ⟶ P, r ≫ t = 𝟙 P := by
  classical
  let f : X ⟶ X := {
    app := fun n => TypeCat.ofHom fun x =>
      if (g.app n x : I) = i then x else (SSet.const v ≫ r : X ⟶ X).app n x
    naturality := by
      intro n m a
      apply ConcreteCategory.hom_ext
      intro x
      have e : g.app m (X.map a x) = g.app n x :=
        ConcreteCategory.congr_hom (g.naturality a) x
      simp only [ConcreteCategory.comp_apply,TypeCat.hom_ofHom,TypeCat.Fun.coe_mk,e]
      split
      · rfl
      · exact ConcreteCategory.congr_hom ((SSet.const v ≫ r : X ⟶ X).naturality a) x }
  have w : stdSimplex.isTerminalObj₀.from X ≫ label i = f ≫ g := by
    ext n x
    change i = g.app _ (if (g.app n x : I) = i then x else (SSet.const v ≫ r : X ⟶ X).app n x)
    split
    · exact Eq.symm (by assumption)
    · exact (atLabel h _).symm
  refine ⟨h.lift _ _ w, h.hom_ext stdSimplex.ext₀ ?_⟩
  rw [Category.assoc,h.lift_snd,Category.id_comp]
  ext n x
  exact ite_eq_left (atLabel h x)

lemma fiberKan [KanComplex X] (h : IsPullback l r (label i) g) : KanComplex P := by
  apply KanComplex.iff.mpr
  intro n j f hf
  obtain ⟨k,hk⟩ := exists_ne j
  obtain ⟨t,ht⟩ := retract h ((f k hk).app _ (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨b,hb⟩ := KanComplex.hornFilling (hf.desc ≫ r)
  refine ⟨b ≫ t,fun a ha => ?_⟩
  have H := congrArg (fun k => horn.ι j a ha ≫ k) hb
  simpa [ht] using congrArg (fun k => k ≫ t) H.symm

lemma injComponents (h : IsPullback l r (label i) g) :
    Function.Injective (mapπ₀ r) := by
  intro a b e
  obtain ⟨x,rfl⟩ := π₀.mk_surjective a
  obtain ⟨t,ht⟩ := retract h x
  simpa only [← mapπ₀_comp_apply,ht,mapπ₀_id_apply] using congrArg (mapπ₀ t) e

def color (g : X ⟶ D I) : π₀ X → I :=
  π₀.lift (fun x => g.app _ x) fun _ _ d => (d.map g).src_eq.symm.trans (d.map g).tgt_eq

lemma inFiber (h : IsPullback l r (label i) g) (a : π₀ X) :
    color g a = i ↔ ∃ b, mapπ₀ r b = a := by
  constructor
  · obtain ⟨x,rfl⟩ := π₀.mk_surjective a
    intro e
    have w : 𝟙 Δ[0] ≫ label i = SSet.yonedaEquiv.symm x ≫ g := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm x),Equiv.apply_symm_apply]
      exact e.symm
    refine ⟨π₀.mk (SSet.yonedaEquiv (h.lift _ _ w)),?_⟩
    rw [mapπ₀_mk,← SSet.yonedaEquiv_comp,h.lift_snd,Equiv.apply_symm_apply]
  · rintro ⟨b,rfl⟩
    obtain ⟨v,rfl⟩ := π₀.mk_surjective b
    exact atLabel h v
open JointFoundations.FND08 (basedClass_surjective basedMap_class)

lemma positiveBij (h : IsPullback l r (label i) g) (n : ℕ) (v : P _⦋0⦌) :
    Function.Bijective (basedMap v r rfl (n+1)) := by
  obtain ⟨t,ht⟩ := retract h v
  have hv : t.app _ (r.app _ v) = v := ConcreteCategory.congr_hom (NatTrans.congr_app ht _) v
  let u := basedMap (r.app _ v) t hv (n+1)
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨u,?_,?_⟩
  · intro a
    obtain ⟨b,rfl⟩ := basedClass_surjective v n a
    refine (congrArg u (basedMap_class v r rfl b)).trans
      ((basedMap_class _ t hv _).trans (congrArg (basedClass v) (Subtype.ext ?_)))
    change (b.val ≫ r) ≫ t = b.val
    rw [Category.assoc,ht,Category.comp_id]
  · intro a
    obtain ⟨b,rfl⟩ := basedClass_surjective (r.app _ v) n a
    refine (congrArg (basedMap v r rfl (n+1)) (basedMap_class _ t hv b)).trans
      ((basedMap_class _ r rfl _).trans (congrArg (basedClass _) (Subtype.ext ?_)))
    change (b.val ≫ t) ≫ r = b.val
    have w : stdSimplex.isTerminalObj₀.from Δ[n+1] ≫ label i = b.val ≫ g := by
      apply discreteEq _ _ (BoundaryInclusion (n+1))
        (m := op ⦋n⦌) (SSet.yonedaEquiv (boundary.ι (0 : Fin (n+2))))
      rw [← Category.assoc (BoundaryInclusion _) b.val,b.property,SSet.const_comp,atLabel h]
      unfold label
      rw [SSet.comp_const,SSet.comp_const]
    let z := h.lift _ _ w
    have hz : z ≫ r = b.val := h.lift_snd _ _ _
    rw [← hz,Category.assoc z r t,ht,Category.comp_id]

lemma higherComp (r : X ⟶ Y) (f : Y ⟶ Z) (n : ℕ) (v : X _⦋0⦌) :
    basedMap v (r ≫ f) rfl (n+1) =
    basedMap (r.app _ v) f rfl (n+1) ∘ basedMap v r rfl (n+1) := by
  funext x
  obtain ⟨y,rfl⟩ := π₀.mk_surjective (X := (EvaluationFiber v n).toSSet) x
  rfl

lemma fiberComponents (f : X ⟶ Y) (g : Y ⟶ D I) (hf : Function.Bijective (mapπ₀ f))
    {a : Q ⟶ Δ[0]} {b : Q ⟶ Y}
    (h : IsPullback l r (label i) (f ≫ g)) (k : IsPullback a b (label i) g)
    (p : P ⟶ Q) (w : p ≫ b = r ≫ f) : Function.Bijective (mapπ₀ p) := by
  have sq (x : π₀ P) : mapπ₀ b (mapπ₀ p x) = mapπ₀ f (mapπ₀ r x) := by
    rw [← mapπ₀_comp_apply,w,mapπ₀_comp_apply]
  constructor
  · intro x y e
    apply injComponents h
    apply hf.1
    rw [← sq,← sq,e]
  · intro y
    obtain ⟨x,hx⟩ := hf.2 (mapπ₀ b y)
    have e : color (f ≫ g) x = color g (mapπ₀ f x) := by
      obtain ⟨v,rfl⟩ := π₀.mk_surjective x
      rfl
    rw [hx] at e
    obtain ⟨z,hz⟩ := (inFiber h x).mp (e.trans ((inFiber k _).mpr ⟨y,rfl⟩))
    refine ⟨z,injComponents k ?_⟩
    rw [sq,hz,hx]

lemma fiberResult : Mapping.fibers.{u} := by
  intro X Y hx hy f hf I g i P Q l r a b h k p w
  obtain ⟨c,d⟩ := (JointFoundations.FND08.kanWeakCriterion f hx hy).mp hf
  apply (JointFoundations.FND08.kanWeakCriterion p (fiberKan h) (fiberKan k)).mpr
  refine ⟨fiberComponents f g c h k p w,?_⟩
  intro n v
  have e : Function.Bijective (basedMap v (p ≫ b) rfl (n+1)) := by
    rw [w,higherComp]
    exact (d n _).comp (positiveBij h n v)
  rw [higherComp] at e
  have j := positiveBij k n (p.app _ v)
  refine ⟨fun x y hxy => e.1 (congrArg (basedMap (p.app _ v) b rfl (n+1)) hxy),?_⟩
  intro y
  obtain ⟨x,hx⟩ := e.2 (basedMap (p.app _ v) b rfl (n+1) y)
  exact ⟨x,j.1 hx⟩

end MappingProof

theorem JointFoundations.FND08.Mapping.fibers :
    Specs.JointFoundations.FND08.Mapping.fibers.{u} := MappingProof.fiberResult

namespace MappingProof
open JointFoundations.FND08.Models.FiniteProof (Contracts)
open JointFoundations.FND08.Models.Prism (pointEq)
open JointFoundations.FND08.Models (modelAdjunction)
set_option backward.isDefEq.respectTransparency false
variable {C : Diagram.{u}} {q : C ⟶ SSet.stdSimplex} {I : Type u}

lemma constOnModel {X : SSet.{u}} (f : X ⟶ D I) (h : Contracts X) :
    ∃ i : I, f = SSet.const (Y := D I) i := by
  obtain ⟨v,hv⟩ := h
  refine ⟨f.app _ v,?_⟩
  ext n x
  let j := (SimplexCategory.const ⦋0⦌ n.unop 0).op
  have a : f.app _ (X.map j x) = f.app _ x :=
    ConcreteCategory.congr_hom (f.naturality j) x
  have e : π₀.mk (X.map j x) = π₀.mk v := by simpa using pointEq hv (X.map j x)
  exact a.symm.trans (congrArg (color f) e)

lemma discreteIso (hc : Comparison q) (ht : ∀ n, Contracts (C.obj n)) (I : Type u) :
    IsIso (Mapping.compare q (D I)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨n⟩
  rw [isIso_iff_bijective]
  have eq (x : (D I).obj (op n)) :
      ((Mapping.compare q (D I)).app (op n) x).down = SSet.const (Y := D I) x := by
    rw [formula hc]
    have hx : SSet.yonedaEquiv.symm x = SSet.const (Y := D I) x := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hx,SSet.comp_const]
  constructor
  · intro x y h
    have e := (eq x).symm.trans ((congrArg ULift.down h).trans (eq y))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (ht n).choose
  · intro z
    obtain ⟨x,hx⟩ := constOnModel z.down (ht n)
    exact ⟨x,ULift.ext ((eq x).trans hx.symm)⟩

lemma natural : Mapping.naturalModels.{u} := by
  constructor
  · intro K Y f
    constructor
    · rw [← adjPost,Adjunction.homEquiv_naturality_right]
      rfl
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg ULift.up (Category.assoc (Wide.pinch.app n.unop) x.down f).symm
  · intro I B
    have a : IsIso (Mapping.compare PQ.proj B) := by
      apply discreteIso modelAdjunction.1
      intro n
      obtain ⟨H,l,r,_⟩ := JointFoundations.FND08.PQ.Contraction.{u} n
      exact ⟨_,.rel _ _ ⟨JointFoundations.FND08.KanProof.makeHom H l r⟩⟩
    have b : IsIso (Mapping.compare (Wide.pinch ≫ PQ.proj) B) :=
      discreteIso modelAdjunction.2 (fun n => (JointFoundations.FND08.Wide.Contraction n).2) I
    refine ⟨a,?_,b⟩
    have e : pinch B = inv (Mapping.compare PQ.proj B) ≫
        Mapping.compare (Wide.pinch ≫ PQ.proj) B := by rw [← factor,IsIso.inv_hom_id_assoc]
    rw [e]
    infer_instance
end MappingProof

theorem JointFoundations.FND08.Mapping.naturalModels :
    Specs.JointFoundations.FND08.Mapping.naturalModels.{u} := MappingProof.natural

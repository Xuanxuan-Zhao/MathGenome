import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ModelAdjunction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.WideModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
import Mathlib.CategoryTheory.Adjunction.Evaluation

open CategoryTheory SSet Opposite CategoryTheory.Limits
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08.Models
open Specs.JointFoundations.FND08 Models HC
universe u
abbrev L := Specs.JointFoundations.FND08.Models.L.{u}
abbrev R := Specs.JointFoundations.FND08.Models.R.{u}
abbrev unit := Specs.JointFoundations.FND08.Models.unit.{u}
abbrev projection := @Specs.JointFoundations.FND08.Models.projection.{u}

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (C : Diagram.{u})
def adj : L C ⊣ R C := Presheaf.uliftYonedaAdjunction.{0}
  (stdSimplex.leftKanExtension C) (stdSimplex.leftKanExtensionUnit C)

instance unitIso : IsIso (unit C) :=
  Presheaf.isIso_of_isLeftKanExtension.{0} (L C) (unit C)

variable {n m k d : SimplexCategory} {X : SSet.{u}}

def leg (f : stdSimplex.obj m ⟶ X) : C.obj m ⟶ (L C).obj X :=
  (unit C).app m ≫ (L C).map f

lemma leg_comp (j : k ⟶ m) (f : stdSimplex.obj m ⟶ X) :
    C.map j ≫ leg C f = leg C (stdSimplex.map j ≫ f) := by
  unfold leg
  rw [← Category.assoc, (unit C).naturality, Functor.comp_map, Category.assoc, Functor.map_comp]

lemma reprFace (i : X ⟶ stdSimplex.obj n) [Mono i]
    (x : ((L C).obj X).obj (op d)) :
    ∃ (m : SimplexCategory) (f : stdSimplex.obj m ⟶ X) (j : m ⟶ n), Mono j ∧
      f ≫ i = stdSimplex.map j ∧ ∃ a, (leg C f).app (op d) a = x := by
  have col := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension (L C) (unit C) X
  obtain ⟨s,a,ha⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ (Type u)).obj (op d)) col) x
  change (leg C s.hom).app (op d) a = x at ha
  obtain ⟨j,hj⟩ := stdSimplex.{u}.map_surjective (s.hom ≫ i)
  let e := factorThruImage j
  have he : Epi e := by unfold e; infer_instance
  have := isSplitEpi_of_epi e
  let f := stdSimplex.map (section_ e) ≫ s.hom
  have fac : stdSimplex.map e ≫ stdSimplex.map (image.ι j) = s.hom ≫ i := by
    rw [← Functor.map_comp, show e ≫ image.ι j = j from image.fac j, hj]
  have hf : f ≫ i = stdSimplex.map (image.ι j) := by
    unfold f
    rw [Category.assoc, ← fac, ← Category.assoc, ← Functor.map_comp, IsSplitEpi.id,
      CategoryTheory.Functor.map_id stdSimplex, Category.id_comp]
  refine ⟨_, f, image.ι j, inferInstance, hf, (C.map e).app (op d) a, ?_⟩
  have ef : stdSimplex.map e ≫ f = s.hom := by rw [← cancel_mono i, Category.assoc, hf, fac]
  change (C.map e ≫ leg C f).app (op d) a = x
  rw [leg_comp, ef, ha]

lemma faceOfSet (I : Set (V n)) (h : I.Nonempty) :
    ∃ (m : SimplexCategory) (j : m ⟶ n), Mono j ∧ Set.range j.toOrderHom = I := by
  classical
  have : Nonempty I := h.to_subtype
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I)).ne'
  let e := Fintype.orderIsoFinOfCardEq I hr
  let j : ⦋r⦌ ⟶ n := SimplexCategory.Hom.mk
    ⟨fun a => (e a).val, fun _ _ h => (e.monotone h : _ ≤ _)⟩
  refine ⟨_,j,SimplexCategory.mono_iff_injective.mpr (fun _ _ h => e.injective
    (Subtype.ext h)),Set.ext fun y => ⟨?_,?_⟩⟩
  · rintro ⟨a,rfl⟩
    exact (e a).property
  · intro hy
    exact ⟨e.symm ⟨y,hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)⟩

lemma factorFace (j : m ⟶ n) (hj : Mono j) (l : k ⟶ n)
    (h : Set.range l.toOrderHom ⊆ Set.range j.toOrderHom) :
    ∃ a : k ⟶ m, a ≫ j = l := by
  choose f hf using fun x => show ∃ y, j.toOrderHom y = l.toOrderHom x from h ⟨x,rfl⟩
  have hs := j.toOrderHom.monotone.strictMono_of_injective
    (SimplexCategory.mono_iff_injective.mp hj)
  refine ⟨SimplexCategory.Hom.mk ⟨f,fun a b hab => hs.le_iff_le.mp ?_⟩,
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hf))⟩
  rw [hf, hf]
  exact l.toOrderHom.monotone hab

def FaceLaw : Prop :=
  ∃ F : ∀ {n d : SimplexCategory}, Set (V n) → (C.obj n).obj (op d) → Prop,
    (∀ {m n : SimplexCategory} (j : m ⟶ n), Function.Injective j.toOrderHom →
      Mono (C.map j) ∧ ∀ d z, z ∈ Set.range ((C.map j).app (op d)) ↔
        F (Set.range j.toOrderHom) z) ∧
    (∀ {n d} (I J : Set (V n)) (z : (C.obj n).obj (op d)),
      F (I ∩ J) z ↔ F I z ∧ F J z) ∧
    ∀ {n d} (I : Set (V n)) (z : (C.obj n).obj (op d)), F I z → I.Nonempty

lemma monoToSimplex (law : FaceLaw C) (i : X ⟶ stdSimplex.obj n) [Mono i] :
    Mono ((L C).map i) := by
  obtain ⟨F,hF,inter,ne⟩ := law
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨d⟩
  rw [mono_iff_injective]
  intro x y h
  obtain ⟨m,f,j,hj,hf,a,rfl⟩ := reprFace C i x
  obtain ⟨k,g,l,hl,hg,b,rfl⟩ := reprFace C i y
  have aux {s : SimplexCategory} (v : stdSimplex.obj s ⟶ X) (w : s ⟶ n)
      (hv : v ≫ i = stdSimplex.map w) :
      leg C v ≫ (L C).map i = C.map w ≫ (unit C).app n := by
    unfold leg
    rw [Category.assoc, ← Functor.map_comp, hv, (unit C).naturality]
    rfl
  change (leg C f ≫ (L C).map i).app (op d) a =
    (leg C g ≫ (L C).map i).app (op d) b at h
  rw [aux f j hf, aux g l hg] at h
  have he : (C.map j).app (op d) a = (C.map l).app (op d) b :=
    (mono_iff_injective (((unit C).app n).app (op d))).mp inferInstance h
  obtain ⟨mj,rj⟩ := hF j (SimplexCategory.mono_iff_injective.mp hj)
  obtain ⟨ml,rl⟩ := hF l (SimplexCategory.mono_iff_injective.mp hl)
  have hi := (inter (Set.range j.toOrderHom) (Set.range l.toOrderHom)
    ((C.map j).app (op d) a)).mpr
      ⟨(rj _ _).mp ⟨a,rfl⟩,(rl _ _).mp ⟨b,he.symm⟩⟩
  obtain ⟨s,t,ht,eq⟩ := faceOfSet _ (ne _ _ hi)
  rw [← eq] at hi
  obtain ⟨c,hc⟩ := ((hF t (SimplexCategory.mono_iff_injective.mp ht)).2 _ _).mpr hi
  obtain ⟨p,hp⟩ := factorFace j hj t (eq.le.trans Set.inter_subset_left)
  obtain ⟨q,hq⟩ := factorFace l hl t (eq.le.trans Set.inter_subset_right)
  have ha : (C.map p).app (op d) c = a := by
    apply (mono_iff_injective ((C.map j).app (op d))).mp inferInstance
    change (C.map p ≫ C.map j).app (op d) c = _
    rw [← Functor.map_comp, hp, hc]
  have hb : (C.map q).app (op d) c = b := by
    apply (mono_iff_injective ((C.map l).app (op d))).mp inferInstance
    change (C.map q ≫ C.map l).app (op d) c = _
    rw [← Functor.map_comp, hq, hc, he]
  have H : stdSimplex.map p ≫ f = stdSimplex.map q ≫ g := by
    rw [← cancel_mono i, Category.assoc, Category.assoc, hf, hg,
      ← Functor.map_comp, ← Functor.map_comp, hp, hq]
  rw [← ha, ← hb]
  change (C.map p ≫ leg C f).app (op d) c = (C.map q ≫ leg C g).app (op d) c
  rw [leg_comp, leg_comp, H]

private lemma liftToPoint {A B D : Type u} (i : A ⟶ B) [Mono i] [Nonempty D]
    (p : D ⟶ PUnit.{u+1}) : HasLiftingProperty i p := by
  classical
  constructor
  intro f g sq
  let l : B ⟶ D := ↾fun b => if h : ∃ a, i a = b then f h.choose else Classical.arbitrary D
  refine ⟨⟨⟨l,?_,?_⟩⟩⟩
  · apply ConcreteCategory.hom_ext
    intro a
    change (if h : ∃ z, i z = i a then f h.choose else Classical.arbitrary D) = f a
    have h : ∃ z, i z = i a := ⟨a,rfl⟩
    rw [dite_eq_left h, (mono_iff_injective i).mp inferInstance h.choose_spec]
  · exact ConcreteCategory.hom_ext _ _ (fun _ => Subsingleton.elim _ _)

lemma preservesMono (law : FaceLaw C) : (L C).PreservesMonomorphisms := by
  constructor
  intro A B i hi
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y e
  let D := ((L C).obj A).obj d
  have : Nonempty D := ⟨x⟩
  let p : D ⟶ PUnit.{u+1} := ↾fun _ => PUnit.unit
  let g : ((L C).obj B).obj d ⟶ PUnit.{u+1} := ↾fun _ => PUnit.unit
  let adjD := (adj C).comp (evaluationAdjunctionLeft (Type u) d)
  have h : HasLiftingProperty (((L C).map i).app d) p := by
    apply (adjD.hasLiftingProperty_iff i p).mpr
    apply JointFoundations.FND08.liftsAllMonos
    intro r
    apply (adjD.hasLiftingProperty_iff _ p).mp
    have hm := monoToSimplex C law (∂Δ[r].ι)
    exact liftToPoint (((L C).map ∂Δ[r].ι).app d) p
  have sq : CommSq (𝟙 D) (((L C).map i).app d) p g := ⟨rfl⟩
  have inv (a : D) : sq.lift (((L C).map i).app d a) = a :=
    ConcreteCategory.congr_hom sq.fac_left a
  exact (inv x).symm.trans ((congrArg (fun b => sq.lift b) e).trans (inv y))

lemma compare (law : FaceLaw C) (q : C ⟶ stdSimplex) (h : IsIso (q.app ⦋0⦌)) :
    Comparison q := by
  have fac (n : SimplexCategory) :
      (unit C).app n ≫ (projection q).app (stdSimplex.obj n) = q.app n := by
    unfold projection Specs.JointFoundations.FND08.Models.projection
    rw [CategoryTheory.Functor.descOfIsLeftKanExtension_fac_app]
    exact Category.comp_id _
  refine ⟨⟨Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension (L C) (unit C)⟩,
    ⟨adj C⟩, unitIso C, preservesMono C law, fac, ?_⟩
  have : IsIso ((unit C).app ⦋0⦌ ≫ (projection q).app Δ[0]) := by rw [fac]; exact h
  exact IsIso.of_isIso_comp_left ((unit C).app ⦋0⦌) ((projection q).app Δ[0])

lemma lawQ : FaceLaw PQ.Q.{u} := by
  refine ⟨@Specs.JointFoundations.FND08.PQ.Face, PQ.Faces.1, PQ.Faces.2.2, ?_⟩
  rintro n d I z ⟨a,rfl,h⟩
  exact a.ne.mono (h 0)

lemma lawW : FaceLaw Wide.W.{u} := by
  refine ⟨@Specs.JointFoundations.FND08.Wide.Face, Wide.Faces.1, Wide.Faces.2.2, ?_⟩
  rintro n d I z ⟨a,rfl,h⟩
  exact a.low.ne.mono (h.1 0)

open Specs.JointFoundations.FND08.PQ in
lemma flagZero (a b : Flag ⦋0⦌ d) : a = b := by
  have full (x : Flag ⦋0⦌ d) (i : V d) : x.sets i = Set.univ := by
    obtain ⟨j,hj⟩ := x.ne
    apply Set.eq_univ_of_forall
    intro k
    rw [show k = j from Subsingleton.elim (α := Fin 1) _ _]
    exact first x i hj
  apply Specs.JointFoundations.FND08.PQ.Flag.ext
  funext i
  rw [full,full]

lemma zeroIso (q : C ⟶ stdSimplex)
    (h : ∀ d, Nonempty ((C.obj ⦋0⦌).obj (op d)) ∧ Subsingleton ((C.obj ⦋0⦌).obj (op d))) :
    IsIso (q.app ⦋0⦌) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨d⟩
  rw [isIso_iff_bijective]
  obtain ⟨⟨x⟩,hs⟩ := h d
  refine ⟨fun _ _ _ => hs.elim _ _, fun y => ⟨x,?_⟩⟩
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact Subsingleton.elim (α := Fin 1) _ _

theorem modelAdjunction : Specs.JointFoundations.FND08.Models.modelAdjunction.{u} := by
  constructor
  · apply compare PQ.Q lawQ PQ.proj
    apply zeroIso
    intro d
    refine ⟨⟨PQ.mk (PQ.apex _ _)⟩, ⟨?_⟩⟩
    intro x y
    obtain ⟨a,rfl⟩ := PQ.surj x
    obtain ⟨b,rfl⟩ := PQ.surj y
    rw [flagZero a b]
  · apply compare Wide.W lawW (Wide.pinch ≫ PQ.proj)
    apply zeroIso
    intro d
    let a := PQ.apex ⦋0⦌ d
    refine ⟨⟨Wide.mk ⟨a,a,fun _ _ p q _ _ => le_of_eq (Subsingleton.elim (α := Fin 1) _ _)⟩⟩, ⟨?_⟩⟩
    intro x y
    obtain ⟨b,rfl⟩ := Wide.surj x
    obtain ⟨c,rfl⟩ := Wide.surj y
    exact congrArg Wide.mk (Specs.JointFoundations.FND08.Wide.Flag.ext
      (flagZero b.low c.low) (flagZero b.high c.high))

end JointFoundations.FND08.Models

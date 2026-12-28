import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanPullbacks
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanTestLaws
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

open CategoryTheory Limits SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
universe u
open KanProof
namespace TestProof
variable {X Y Z : SSet.{u}} {f g : X ⟶ Y}

lemma onComponents (h : SimpliciallyHomotopic f g) (x : π₀ X) :
    mapπ₀ f x = mapπ₀ g x := by
  obtain ⟨x,rfl⟩ := x.mk_surjective
  induction h with
  | refl => rfl
  | trans _ _ _ _ _ a b => exact a.trans b
  | symm _ _ _ a => exact a.symm
  | rel f g h =>
    rw [mapπ₀_mk,mapπ₀_mk,π₀.mk_eq_mk_iff]
    exact .rel _ _ ⟨vert h.some.toSimplicialObjectHomotopy x⟩

lemma bij (h : SimplicialHomotopyEquivalence f) : Function.Bijective (mapπ₀ f) := by
  obtain ⟨g,a,b⟩ := h
  have l : Function.LeftInverse (mapπ₀ g) (mapπ₀ f) := fun x => by
    rw [← mapπ₀_comp_apply,onComponents a,mapπ₀_id_apply]
  have r : Function.RightInverse (mapπ₀ g) (mapπ₀ f) := fun x => by
    rw [← mapπ₀_comp_apply,onComponents b,mapπ₀_id_apply]
  exact ⟨l.injective,r.surjective⟩

lemma criterion (f : X ⟶ Y) : SimplicialHomotopyEquivalence f ↔
    ∀ D : SSet.{u}, Function.Bijective (mapπ₀ ((ihom D).map f)) := by
  refine ⟨fun h D => bij (powerEquiv D h), fun h => detect f ?_⟩
  intro D
  refine ⟨fun y => ?_,fun x y e => (h D).1 e⟩
  obtain ⟨z,hz⟩ := (h D).2 (π₀.mk y)
  obtain ⟨x,rfl⟩ := z.mk_surjective
  exact ⟨x,hz⟩

lemma compBij (f : X ⟶ Y) (g : Y ⟶ Z) (D : SSet.{u}) :
    mapπ₀ ((ihom D).map (f ≫ g)) =
      mapπ₀ ((ihom D).map g) ∘ mapπ₀ ((ihom D).map f) := by
  rw [CategoryTheory.Functor.map_comp]
  exact funext (mapπ₀_comp_apply _ _)

lemma compose {g : Y ⟶ Z} (a : SimplicialHomotopyEquivalence f)
    (b : SimplicialHomotopyEquivalence g) : SimplicialHomotopyEquivalence (f ≫ g) := by
  rw [criterion]
  intro D
  rw [compBij]
  exact (bij (powerEquiv D b)).comp (bij (powerEquiv D a))

lemma left {g : Y ⟶ Z} (b : SimplicialHomotopyEquivalence g)
    (c : SimplicialHomotopyEquivalence (f ≫ g)) : SimplicialHomotopyEquivalence f := by
  apply (criterion _).2
  intro D
  have h := (criterion _).1 c D
  rw [compBij,Function.Bijective.of_comp_iff' (bij (powerEquiv D b))] at h
  exact h

lemma right {g : Y ⟶ Z} (a : SimplicialHomotopyEquivalence f)
    (c : SimplicialHomotopyEquivalence (f ≫ g)) : SimplicialHomotopyEquivalence g := by
  apply (criterion _).2
  intro D
  have h := (criterion _).1 c D
  rw [compBij,Function.Bijective.of_comp_iff _ (bij (powerEquiv D a))] at h
  exact h

lemma iso (e : X ≅ Y) : SimplicialHomotopyEquivalence e.hom :=
  ⟨e.inv,by rw [e.hom_inv_id]; exact .refl _,by rw [e.inv_hom_id]; exact .refl _⟩

lemma test (f : X ⟶ Y) : Specs.JointFoundations.FND08.KanTest f ↔ ∀ L : SSet.{u}, KanComplex L →
    SimplicialHomotopyEquivalence ((pre f).app L) := by
  have eq (L : SSet.{u}) : (pre f).app L ≫ (kanExponentialIso X L).hom =
      (kanExponentialIso Y L).hom ≫ ExponentialPrecomp f L := by
    ext n x
    exact kanExponentialIso_pre f n.unop.len x
  constructor
  · intro h L k
    apply left (iso (kanExponentialIso X L))
    rw [eq]
    exact compose (iso _) (h L k)
  · intro h L k
    apply right (iso (kanExponentialIso Y L))
    rw [← eq]
    exact compose (h L k) (iso _)


open CartesianMonoidalCategory in
lemma preHom (L : SSet.{u}) (h : SimpliciallyHomotopic f g) :
    SimpliciallyHomotopic ((pre f).app L) ((pre g).app L) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
  | rel f g h =>
    obtain ⟨H⟩ := h
    let D := (ihom Y).obj L
    let a : X ⊗ (D ⊗ Δ[1]) ⟶ X ⊗ Δ[1] := X ◁ snd D Δ[1]
    let b : X ⊗ (D ⊗ Δ[1]) ⟶ D := snd _ _ ≫ fst _ _
    refine .rel _ _ ⟨makeHom (curry (lift (a ≫ H.h) b ≫ uncurry (𝟙 D))) ?_ ?_⟩
    · apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,uncurry_pre]
      conv_rhs => rw [← H.h₀]
      rfl
    · apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,uncurry_pre]
      conv_rhs => rw [← H.h₁]
      rfl

lemma square {A B C D : SSet.{u}} {a : A ⟶ B} {b : B ⟶ D}
    {c : A ⟶ C} {d : C ⟶ D} (e : a ≫ b = c ≫ d) (L : SSet.{u}) :
    (pre b).app L ≫ (pre a).app L = (pre d).app L ≫ (pre c).app L := by
  simpa only [pre_map,NatTrans.comp_app] using congrArg (fun i : A ⟶ D => (pre i).app L) e

end TestProof
open TestProof

theorem kanTestOfHomotopyEquivalence :
    Specs.JointFoundations.FND08.kanTestOfHomotopyEquivalence.{u} := by
  rintro X Y f ⟨g,h,k⟩
  apply (test f).2
  intro L _
  refine ⟨(pre g).app L,?_,?_⟩
  · simpa only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app] using preHom L k
  · simpa only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app] using preHom L h

theorem kanTestTwoOfThree : Specs.JointFoundations.FND08.kanTestTwoOfThree.{u} := by
  intro X Y Z f g
  rw [test,test,test,pre_map]
  exact ⟨fun a b L k => compose (b L k) (a L k),
    fun a c L k => left (a L k) (c L k),fun b c L k => right (b L k) (c L k)⟩

theorem kanTestDetect : Specs.JointFoundations.FND08.kanTestDetect.{u} := by
  intro X Y _ _ f h
  rw [test] at h
  obtain ⟨z,hz⟩ := (bij (h X inferInstance)).2 (π₀.mk (encode (𝟙 X)))
  obtain ⟨x,rfl⟩ := z.mk_surjective
  let g := decode x
  have l : π₀.mk (encode (f ≫ g)) = π₀.mk (encode (𝟙 X)) := by
    unfold g
    rw [encode_pre,encode_decode]
    exact hz
  refine ⟨g,by simpa only [decode_encode] using decodeHom _ _ l,?_⟩
  have e := congrArg (mapπ₀ ((ihom X).map f)) l
  rw [mapπ₀_mk,mapπ₀_mk,← encode_comp,← encode_comp,Category.assoc,Category.id_comp] at e
  have r : π₀.mk (encode (g ≫ f)) = π₀.mk (encode (𝟙 Y)) := by
    apply (bij (h Y inferInstance)).1
    rw [mapπ₀_mk,mapπ₀_mk,← encode_pre,← encode_pre,Category.comp_id]
    exact e
  simpa only [decode_encode] using decodeHom _ _ r

theorem kanTestPushout : Specs.JointFoundations.FND08.kanTestPushout.{u} := by
  intro P A V W P' A' V' W' l r f q l' r' f' q' _ _ h h' a v w p ef eq el er ha hv hw
  apply (test p).2
  intro L k
  have pb : IsPullback ((pre l).app L) ((pre r).app L) ((pre f).app L) ((pre q).app L) :=
    h.op.flip.map (internalHom.flip.obj L)
  have pb' : IsPullback ((pre l').app L) ((pre r').app L) ((pre f').app L) ((pre q').app L) :=
    h'.op.flip.map (internalHom.flip.obj L)
  exact kanPullbackEquivalence pb' pb (kanRestriction q' L) (kanRestriction q L)
    ((pre a).app L) ((pre v).app L) ((pre w).app L) ((pre p).app L)
    (square ef.symm L) (square eq.symm L) (square el L) (square er L)
    ((test _).1 ha L k) ((test _).1 hv L k) ((test _).1 hw L k)

namespace TestProof
variable {X Y : SSet.{u}}

lemma transport (q : X ⟶ Y) (hq : IsKanFibration q) (x y : Y _⦋0⦌)
    (h : π₀.mk x = π₀.mk y) :
    (∃ v, q.app _ v = x) ↔ (∃ v, q.app _ v = y) := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | refl => rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b
  | rel x y e =>
    obtain ⟨e⟩ := e
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨t,_,ht⟩ := fill hq 0 e.edge (fun _ => v) (by simp) (by
        intro j hj
        fin_cases j
        · contradiction
        · exact hv.trans e.src_eq.symm)
      exact ⟨X.δ 0 t,by rw [δ_naturality_apply,ht,e.tgt_eq]⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨u,d,hd⟩ := liftEnd hq e
      exact ⟨u,by rw [← d.src_eq,δ_naturality_apply,hd,e.src_eq]⟩

lemma onto (q : X ⟶ Y) (hq : IsKanFibration q) (e : SimplicialHomotopyEquivalence q) :
    Function.Surjective (q.app (Opposite.op ⦋0⦌)) := by
  intro y
  obtain ⟨z,hz⟩ := (bij e).2 (π₀.mk y)
  obtain ⟨x,rfl⟩ := z.mk_surjective
  exact (transport q hq (q.app _ x) y hz).mp ⟨x,rfl⟩

lemma projection {A V W P : SSet.{u}} [KanComplex A] [KanComplex V] [KanComplex W]
    {l : P ⟶ A} {r : P ⟶ V} {f : A ⟶ W} {q : V ⟶ W}
    (h : IsPullback l r f q) (hq : IsKanFibration q) (e : SimplicialHomotopyEquivalence q) :
    SimplicialHomotopyEquivalence l := by
  exact kanPullbackEquivalence h (IsPullback.id_horiz f) hq
    ((kanFibration_iff_fibration _).2 inferInstance) (𝟙 A) q (𝟙 W) l
    (by simp) rfl (by simp) h.w (iso (Iso.refl _)) e (iso (Iso.refl _))

lemma vertexLift {P A V W : SSet.{u}} {l : P ⟶ A} {r : P ⟶ V} {f : A ⟶ W} {q : V ⟶ W}
    (h : IsPullback l r f q) (a : A _⦋0⦌) (v : V _⦋0⦌) (e : f.app _ a = q.app _ v) :
    ∃ x, l.app _ x = a ∧ r.app _ x = v := by
  have w : yonedaEquiv.symm a ≫ f = yonedaEquiv.symm v ≫ q := by
    rw [yonedaEquiv_symm_comp,yonedaEquiv_symm_comp,e]
  refine ⟨yonedaEquiv (h.lift _ _ w),?_,?_⟩
  · rw [← yonedaEquiv_comp,h.lift_fst,Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp,h.lift_snd,Equiv.apply_symm_apply]

lemma relative {C D Z B : SSet.{u}} [KanComplex Z] [KanComplex B]
    (i : C ⟶ D) [Mono i] (p : Z ⟶ B) (hi : KanTest i)
    (s : internalHom.PullbackObjObj i p) : SimplicialHomotopyEquivalence s.π := by
  have pb : IsPullback s.fst s.snd ((ihom C).map p) ((pre i).app B) := s.isPullback
  apply left (projection (A := (ihom C).obj Z) (V := (ihom D).obj B) (W := (ihom C).obj B) pb (kanRestriction i B) ((test i).1 hi B inferInstance))
  erw [s.π_fst]
  exact (test i).1 hi Z inferInstance

lemma solveVertex {P A V W T : SSet.{u}} {l : P ⟶ A} {r : P ⟶ V} {f : A ⟶ W} {q : V ⟶ W}
    (h : IsPullback l r f q) (m : T ⟶ P) (u : T ⟶ A) (v : T ⟶ V)
    (hu : m ≫ l = u) (hv : m ≫ r = v) (sur : Function.Surjective (m.app (Opposite.op ⦋0⦌)))
    (a : A _⦋0⦌) (b : V _⦋0⦌) (e : f.app _ a = q.app _ b) :
    ∃ x, u.app _ x = a ∧ v.app _ x = b := by
  obtain ⟨y,hy,ky⟩ := vertexLift h a b e
  obtain ⟨x,rfl⟩ := sur y
  subst u v
  exact ⟨x,hy,ky⟩

lemma solve {C D Z B : SSet.{u}} (i : C ⟶ D) (p : Z ⟶ B)
    (s : internalHom.PullbackObjObj i p) (sur : Function.Surjective (s.π.app (Opposite.op ⦋0⦌))) :
    HasLiftingProperty i p := by
  constructor
  intro f g sq
  have e : ((ihom C).map p).app _ (encode f) = ((pre i).app B).app _ (encode g) := by
    rw [← encode_comp,← encode_pre,sq.w]
  obtain ⟨x,a,b⟩ := solveVertex (A := (ihom C).obj Z) (V := (ihom D).obj B)
    (W := (ihom C).obj B) (T := (ihom D).obj Z) s.isPullback s.π
    ((pre i).app Z) ((ihom D).map p) s.π_fst s.π_snd sur (encode f) (encode g) e
  refine ⟨⟨⟨decode x,?_,?_⟩⟩⟩
  · have eq : encode (i ≫ decode x) = encode f := by rw [encode_pre,encode_decode,a]
    simpa only [decode_encode] using congrArg decode eq
  · have eq : encode (decode x ≫ p) = encode g := by rw [encode_comp,encode_decode,b]
    simpa only [decode_encode] using congrArg decode eq

end TestProof

theorem kanTestLift : Specs.JointFoundations.FND08.kanTestLift.{u} := by
  intro C D Z B _ _ i _ p hi hp
  let s := Functor.PullbackObjObj.ofHasPullback internalHom i p
  exact solve i p s (onto s.π (kanRelativeExponential i p hp s) (relative i p hi s))

end JointFoundations.FND08

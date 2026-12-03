import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.QuillenA
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Batteries.Tactic.OpenPrivate

/-! The comma category of a functor and the target identity gives a zigzag between the two
nerves. The projection to the source has a section and a natural transformation. For the
projection to the target, the pullback over a simplex is the nerve of a comma category with
one variable in the finite ordinal. Its realized nerve is contractible by moving that variable
to the terminal vertex, or to the initial vertex for the other orientation. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Convexity
open scoped Simplicial

universe u v

namespace KTheoryFoundations.QuillenA

open TopologyModelSpec
open KTheoryFoundations.Topology (whiteheadCompatibility classifyingNatTrans classifyingInitialContraction
  classifyingTerminalContraction realizationWhitehead simplexwiseWeakEquivalence)

open private weak_comp weak_cancel_right weak_cancel_left weak_iso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
open private classifyingMap classifyingMap_comp classifyingMap_id
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem weak_of_homotopic {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) (hf : IsWeakEquivalence f) : IsWeakEquivalence g :=
  (whiteheadCompatibility g).2
    (P202.Topology.weakHomotopyEquivalence_of_homotopic h ((whiteheadCompatibility f).1 hf))

private theorem weak_of_retraction {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {r : C(X, Y)} {s : C(Y, X)}
    (hs : r.comp s = ContinuousMap.id Y)
    (h : (s.comp r).Homotopic (ContinuousMap.id X)) : IsWeakEquivalence r := by
  apply (whiteheadCompatibility _).2
  exact P202.Topology.weakHomotopyEquivalence_of_deformation r s
    (fun y ↦ congrFun (congrArg DFunLike.coe hs) y) h.some.symm

private theorem weak_of_contractible {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace X] [ContractibleSpace Y]
    (f : C(X, Y)) : IsWeakEquivalence f := by
  obtain ⟨x, hx⟩ := id_nullhomotopic X
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  -- Both constant maps factor through a point.
  have hX : IsWeakEquivalence (ContinuousMap.const X (PUnit.unit : PUnit.{1})) :=
    weak_of_retraction (s := ContinuousMap.const _ x) (by ext) hx.symm
  have hY : IsWeakEquivalence (ContinuousMap.const Y (PUnit.unit : PUnit.{1})) :=
    weak_of_retraction (s := ContinuousMap.const _ y) (by ext) hy.symm
  exact (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_of_comp f _
    ((whiteheadCompatibility _).1 hY) ((whiteheadCompatibility _).1 hX))

private theorem contractible_of_weaklyContractible {X : SSet.{u}}
    (h : QuillenASpec.WeaklyContractible (realization.obj X)) :
    ContractibleSpace (realization.obj X) := by
  let D := realization.obj (Δ[0] : SSet.{u})
  let d : D := simplexMap (X := Δ[0]) (SSet.yonedaEquiv (𝟙 _))
    (ULift.up (StdSimplex.single 0))
  let f : C(realization.obj X, D) := ContinuousMap.const _ d
  have hD : Subsingleton D := (TopCat.homeoOfIso (SSet.toTopSimplex.app ⦋0⦌)).injective.subsingleton
  let : Nonempty D := ⟨d⟩
  have hf : IsWeakEquivalence f := by
    have hp : IsWeakEquivalence (ContinuousMap.const D (PUnit.unit : PUnit.{1})) :=
      weak_of_contractible _
    exact (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_of_comp f _
      ((whiteheadCompatibility _).1 hp) ((whiteheadCompatibility _).1 h))
  obtain ⟨g, hg, _⟩ := realizationWhitehead f hf
  exact (contractible_iff_id_nullhomotopic _).2 ⟨g d, hg.symm⟩

section SmallCategories

variable {A B D X T : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory D]
  [SmallCategory X] [SmallCategory T]

private def assembleComma {L : A ⥤ T} {R : B ⥤ T} (U : X ⥤ A) (V : X ⥤ B)
    (α : U ⋙ L ⟶ V ⋙ R) : X ⥤ Comma L R where
  obj x := ⟨U.obj x, V.obj x, α.app x⟩
  map f := ⟨U.map f, V.map f, α.naturality f⟩

private theorem assembleComma_eta {L : A ⥤ T} {R : B ⥤ T} (M : X ⥤ Comma L R) :
    assembleComma (M ⋙ Comma.fst L R) (M ⋙ Comma.snd L R)
      (Functor.whiskerLeft M (Comma.natTrans L R)) = M := by
  rfl

private def commaRightLift (L : A ⥤ T) (R : D ⥤ T) (M : X ⥤ Comma L (𝟭 T))
    (N : X ⥤ D) (h : M ⋙ Comma.snd L (𝟭 T) = N ⋙ R) : X ⥤ Comma L R :=
  assembleComma (M ⋙ Comma.fst L (𝟭 T)) N
    (Functor.whiskerLeft M (Comma.natTrans L (𝟭 T)) ≫ eqToHom h)

private theorem commaRightLift_preRight (L : A ⥤ T) (R : D ⥤ T) (M : X ⥤ Comma L (𝟭 T))
    (N : X ⥤ D) (h : M ⋙ Comma.snd L (𝟭 T) = N ⋙ R) :
    commaRightLift L R M N h ⋙ Comma.preRight L R (𝟭 T) = M := by
  change assembleComma (R := 𝟭 T) (M ⋙ Comma.fst L (𝟭 T)) (N ⋙ R)
    (Functor.whiskerLeft M (Comma.natTrans L (𝟭 T)) ≫ eqToHom h) = M
  generalize N ⋙ R = W at h ⊢
  subst W
  rw [eqToHom_refl, Category.comp_id, assembleComma_eta]

private theorem commaRightLift_eta (L : A ⥤ T) (R : D ⥤ T) (M : X ⥤ Comma L R) :
    commaRightLift L R (M ⋙ Comma.preRight L R (𝟭 T)) (M ⋙ Comma.snd L R) rfl = M := by
  unfold commaRightLift
  rw [eqToHom_refl, Category.comp_id]
  exact assembleComma_eta M

private theorem commaRightPullback (L : A ⥤ T) (R : D ⥤ T) :
    IsPullback (C := Cat.{u,u}) (Comma.preRight L R (𝟭 T)).toCatHom
      (Comma.snd L R).toCatHom (Comma.snd L (𝟭 T)).toCatHom R.toCatHom := by
  refine IsPullback.of_isLimit' ⟨rfl⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  have h := congrArg Cat.Hom.toFunctor s.condition
  refine ⟨(commaRightLift L R s.fst.toFunctor s.snd.toFunctor h).toCatHom, ?_, rfl, ?_⟩
  · exact congrArg Functor.toCatHom (commaRightLift_preRight L R _ _ h)
  · intro m hm hn
    have uniq (P : s.pt ⥤ Comma L (𝟭 T)) (Q : s.pt ⥤ D)
        (e : P ⋙ Comma.snd L (𝟭 T) = Q ⋙ R)
        (hP : m.toFunctor ⋙ Comma.preRight L R (𝟭 T) = P)
        (hQ : m.toFunctor ⋙ Comma.snd L R = Q) :
        m.toFunctor = commaRightLift L R P Q e := by
      subst P Q
      exact (commaRightLift_eta L R m.toFunctor).symm
    exact Cat.ext (uniq _ _ h (congrArg Cat.Hom.toFunctor hm) (congrArg Cat.Hom.toFunctor hn))

private def commaLeftLift (L : D ⥤ T) (R : B ⥤ T) (M : X ⥤ Comma (𝟭 T) R)
    (N : X ⥤ D) (h : M ⋙ Comma.fst (𝟭 T) R = N ⋙ L) : X ⥤ Comma L R :=
  assembleComma N (M ⋙ Comma.snd (𝟭 T) R)
    (eqToHom h.symm ≫ Functor.whiskerLeft M (Comma.natTrans (𝟭 T) R))

private theorem commaLeftLift_preLeft (L : D ⥤ T) (R : B ⥤ T) (M : X ⥤ Comma (𝟭 T) R)
    (N : X ⥤ D) (h : M ⋙ Comma.fst (𝟭 T) R = N ⋙ L) :
    commaLeftLift L R M N h ⋙ Comma.preLeft L (𝟭 T) R = M := by
  change assembleComma (L := 𝟭 T) (N ⋙ L) (M ⋙ Comma.snd (𝟭 T) R)
    (eqToHom h.symm ≫ Functor.whiskerLeft M (Comma.natTrans (𝟭 T) R)) = M
  generalize N ⋙ L = W at h ⊢
  subst W
  rw [eqToHom_refl, Category.id_comp, assembleComma_eta]

private theorem commaLeftLift_eta (L : D ⥤ T) (R : B ⥤ T) (M : X ⥤ Comma L R) :
    commaLeftLift L R (M ⋙ Comma.preLeft L (𝟭 T) R) (M ⋙ Comma.fst L R) rfl = M := by
  unfold commaLeftLift
  rw [eqToHom_refl, Category.id_comp]
  exact assembleComma_eta M

private theorem commaLeftPullback (L : D ⥤ T) (R : B ⥤ T) :
    IsPullback (C := Cat.{u,u}) (Comma.preLeft L (𝟭 T) R).toCatHom
      (Comma.fst L R).toCatHom (Comma.fst (𝟭 T) R).toCatHom L.toCatHom := by
  refine IsPullback.of_isLimit' ⟨rfl⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  have h := congrArg Cat.Hom.toFunctor s.condition
  refine ⟨(commaLeftLift L R s.fst.toFunctor s.snd.toFunctor h).toCatHom, ?_, rfl, ?_⟩
  · exact congrArg Functor.toCatHom (commaLeftLift_preLeft L R _ _ h)
  · intro m hm hn
    have uniq (P : s.pt ⥤ Comma (𝟭 T) R) (Q : s.pt ⥤ D)
        (e : P ⋙ Comma.fst (𝟭 T) R = Q ⋙ L)
        (hP : m.toFunctor ⋙ Comma.preLeft L (𝟭 T) R = P)
        (hQ : m.toFunctor ⋙ Comma.fst L R = Q) :
        m.toFunctor = commaLeftLift L R P Q e := by
      subst P Q
      exact (commaLeftLift_eta L R m.toFunctor).symm
    exact Cat.ext (uniq _ _ h (congrArg Cat.Hom.toFunctor hm) (congrArg Cat.Hom.toFunctor hn))

private theorem contractible_of_factorization {C D : Type u} [SmallCategory C] [SmallCategory D]
    (r : C ⥤ D) (s : D ⥤ C) (hD : ContractibleSpace (classifyingSpace.obj (Cat.of D)))
    (h : (classifyingMap (𝟭 C)).Homotopic (classifyingMap (r ⋙ s))) :
    ContractibleSpace (classifyingSpace.obj (Cat.of C)) := by
  let := hD
  obtain ⟨d, hd⟩ := id_nullhomotopic (classifyingSpace.obj (Cat.of D))
  rw [classifyingMap_id, classifyingMap_comp] at h
  exact (contractible_iff_id_nullhomotopic _).2 ⟨classifyingMap s d,
    h.trans ((ContinuousMap.Homotopic.refl (classifyingMap s)).comp
      (hd.comp (ContinuousMap.Homotopic.refl (classifyingMap r))))⟩

private theorem contractible_comma_of_terminal (L : A ⥤ T) (R : D ⥤ T) {t : D}
    (ht : IsTerminal t)
    (hc : ContractibleSpace (classifyingSpace.obj (Cat.of (CostructuredArrow L (R.obj t))))) :
    ContractibleSpace (classifyingSpace.obj (Cat.of (Comma L R))) := by
  let r := (Comma.fst L R).toCostructuredArrow L (R.obj t)
    (fun x ↦ x.hom ≫ R.map (ht.from x.right)) (by
      intro x y f
      change L.map f.left ≫ y.hom ≫ R.map (ht.from y.right) =
        x.hom ≫ R.map (ht.from x.right)
      rw [← Category.assoc, f.w, Category.assoc, ← R.map_comp, ht.hom_ext (f.right ≫ ht.from y.right) (ht.from x.right)])
  let s : CostructuredArrow L (R.obj t) ⥤ Comma L R :=
    { obj x := ⟨x.left, t, x.hom⟩
      map f := ⟨f.left, 𝟙 _, by simp⟩ }
  let η : 𝟭 (Comma L R) ⟶ r ⋙ s :=
    { app x := ⟨𝟙 _, ht.from x.right, by
        change L.map (𝟙 x.left) ≫ (x.hom ≫ R.map (ht.from x.right)) = x.hom ≫ R.map (ht.from x.right)
        rw [L.map_id, Category.id_comp]⟩
      naturality x y f := by
        apply CommaMorphism.ext
        · change f.left ≫ 𝟙 y.left = 𝟙 x.left ≫ f.left
          rw [Category.comp_id, Category.id_comp]
        · exact ht.hom_ext _ _ }
  exact contractible_of_factorization r s hc (classifyingNatTrans η)

private theorem contractible_comma_of_initial (L : D ⥤ T) (R : B ⥤ T) {t : D}
    (ht : IsInitial t)
    (hc : ContractibleSpace (classifyingSpace.obj (Cat.of (StructuredArrow (L.obj t) R)))) :
    ContractibleSpace (classifyingSpace.obj (Cat.of (Comma L R))) := by
  let r := (Comma.snd L R).toStructuredArrow (L.obj t) R
    (fun x ↦ L.map (ht.to x.left) ≫ x.hom) (by
      intro x y f
      change (L.map (ht.to x.left) ≫ x.hom) ≫ R.map f.right =
        L.map (ht.to y.left) ≫ y.hom
      rw [Category.assoc, ← f.w, ← Category.assoc, ← L.map_comp, ht.hom_ext (ht.to x.left ≫ f.left) (ht.to y.left)])
  let s : StructuredArrow (L.obj t) R ⥤ Comma L R :=
    { obj x := ⟨t, x.right, x.hom⟩
      map f := ⟨𝟙 _, f.right, by simp⟩ }
  let η : r ⋙ s ⟶ 𝟭 (Comma L R) :=
    { app x := ⟨ht.to x.left, 𝟙 _, by
        change L.map (ht.to x.left) ≫ x.hom = (L.map (ht.to x.left) ≫ x.hom) ≫ R.map (𝟙 x.right)
        rw [R.map_id, Category.comp_id]⟩
      naturality x y f := by
        apply CommaMorphism.ext
        · exact ht.hom_ext _ _
        · change f.right ≫ 𝟙 y.right = 𝟙 x.right ≫ f.right
          rw [Category.comp_id, Category.id_comp] }
  exact contractible_of_factorization r s hc (classifyingNatTrans η).symm

private theorem classifying_contractible_of_terminal {C : Type u} [SmallCategory C] {c : C}
    (hc : IsTerminal c) : ContractibleSpace (classifyingSpace.obj (Cat.of C)) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨classifyingVertex c, classifyingTerminalContraction hc⟩

private theorem weakProjectionOfSimplexPullbacks {P B : Type u} [SmallCategory P] [SmallCategory B]
    (p : P ⥤ B)
    (h : ∀ (n : ℕ) (G : ULift.{u} (Fin (n + 1)) ⥤ B),
      ∃ (Q : Cat.{u,u}) (k : Q ⟶ Cat.of P) (q : Q ⟶ Cat.of (ULift.{u} (Fin (n + 1)))),
        IsPullback k q p.toCatHom G.toCatHom ∧ ContractibleSpace (classifyingSpace.obj Q)) :
    IsWeakEquivalence (classifyingMap p) := by
  let π := nerveMap p
  let eπ : π ≫ 𝟙 (nerve B) = π := Category.comp_id π
  apply simplexwiseWeakEquivalence π eπ
  intro n σ
  let e := SSet.stdSimplex.isoNerve.{u} n
  let base : nerve (ULift.{u} (Fin (n + 1))) ⟶ nerve B := e.inv ≫ σ
  let g : Cat.of (ULift.{u} (Fin (n + 1))) ⟶ Cat.of B := nerveFunctor.{u,u}.preimage base
  have hg : nerveFunctor.map g = e.inv ≫ σ := CategoryTheory.Functor.map_preimage _ _
  obtain ⟨Q, k, q, H, hQ⟩ := h n g.toFunctor
  let k' := nerveFunctor.map k
  let q' := nerveFunctor.map q
  have H' : IsPullback k' q' π (nerveFunctor.map g) := nerveFunctor.map_isPullback H
  have Hσ : IsPullback k' (q' ≫ e.inv) π σ := by
    refine H'.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · exact (Category.comp_id π).trans (Category.id_comp π).symm
    · exact (Category.comp_id _).trans hg
  have hI : ContractibleSpace (classifyingSpace.obj (Cat.of (ULift.{u} (Fin (n + 1))))) :=
    classifying_contractible_of_terminal isTerminalTop
  let : ContractibleSpace (realization.obj (nerveFunctor.obj Q)) := hQ
  let : ContractibleSpace (realization.obj (nerve (ULift.{u} (Fin (n + 1))))) := hI
  let : ContractibleSpace (realization.obj (Δ[n] : SSet.{u})) :=
    (TopCat.homeoOfIso (realization.mapIso e)).contractibleSpace
  have hq : IsWeakEquivalence (realization.map (q' ≫ e.inv)).hom := weak_of_contractible _
  have hProjection : IsWeakEquivalence (realization.map (pullback.snd π σ)).hom := by
    have he : Hσ.isoPullback.inv ≫ q' ≫ e.inv = pullback.snd π σ := Hσ.isoPullback_inv_snd
    exact he ▸ weak_comp (weak_iso Hσ.isoPullback.symm) hq
  let j := pullback.snd (𝟙 (nerve B)) σ
  have : IsIso j := (IsPullback.of_hasPullback (𝟙 (nerve B)) σ).isIso_snd_of_isIso
  refine weak_cancel_right (g := j) (weak_iso (asIso j)) ?_
  simpa [TopologyBisimplicialSpec.simplexPullbackMap, j] using hProjection

private theorem weakClassifyingRetraction {C D : Type u} [SmallCategory C] [SmallCategory D]
    (r : C ⥤ D) (s : D ⥤ C) (hr : s ⋙ r = 𝟭 D)
    (h : (classifyingMap (r ⋙ s)).Homotopic (classifyingMap (𝟭 C))) :
    IsWeakEquivalence (classifyingMap r) := by
  rw [classifyingMap_comp, classifyingMap_id] at h
  apply weak_of_retraction (s := classifyingMap s) _ h
  rw [← classifyingMap_comp, hr, classifyingMap_id]

private theorem costructuredArrowCriterionSmall (F : A ⥤ B)
    (h : ∀ b : B, ContractibleSpace (classifyingSpace.obj (Cat.of (CostructuredArrow F b)))) :
    IsWeakEquivalence (classifyingMap F) := by
  let r := Comma.fst F (𝟭 B)
  let p := Comma.snd F (𝟭 B)
  let s : A ⥤ Comma F (𝟭 B) := assembleComma (𝟭 A) F (𝟙 F)
  let α : r ⋙ s ⟶ 𝟭 (Comma F (𝟭 B)) :=
    { app x := ⟨𝟙 _, x.hom, by simp [r, s, assembleComma]⟩
      naturality x y f := by
        apply CommaMorphism.ext
        · simp [r, s, assembleComma]
        · simp [r, s, assembleComma] }
  have hr : IsWeakEquivalence (classifyingMap r) :=
    weakClassifyingRetraction r s rfl (classifyingNatTrans α)
  have hp : IsWeakEquivalence (classifyingMap p) := by
    apply weakProjectionOfSimplexPullbacks
    intro n G
    refine ⟨Cat.of (Comma F G), (Comma.preRight F G (𝟭 B)).toCatHom,
      (Comma.snd F G).toCatHom, commaRightPullback F G, ?_⟩
    exact contractible_comma_of_terminal F G isTerminalTop (h (G.obj ⊤))
  have hcomp : IsWeakEquivalence (classifyingMap (r ⋙ F)) :=
    weak_of_homotopic (classifyingNatTrans (Comma.natTrans F (𝟭 B))).symm hp
  exact weak_cancel_left (f := nerveMap r) (g := nerveMap F) hr hcomp

private theorem structuredArrowCriterionSmall (F : A ⥤ B)
    (h : ∀ b : B, ContractibleSpace (classifyingSpace.obj (Cat.of (StructuredArrow b F)))) :
    IsWeakEquivalence (classifyingMap F) := by
  let r := Comma.snd (𝟭 B) F
  let p := Comma.fst (𝟭 B) F
  let s : A ⥤ Comma (𝟭 B) F := assembleComma F (𝟭 A) (𝟙 F)
  let α : 𝟭 (Comma (𝟭 B) F) ⟶ r ⋙ s :=
    { app x := ⟨x.hom, 𝟙 _, by simp [r, s, assembleComma]⟩
      naturality x y f := by
        apply CommaMorphism.ext
        · simpa [r, s, assembleComma] using f.w
        · simp [r, s, assembleComma] }
  have hr : IsWeakEquivalence (classifyingMap r) :=
    weakClassifyingRetraction r s rfl (classifyingNatTrans α).symm
  have hp : IsWeakEquivalence (classifyingMap p) := by
    apply weakProjectionOfSimplexPullbacks
    intro n G
    refine ⟨Cat.of (Comma G F), (Comma.preLeft G (𝟭 B) F).toCatHom,
      (Comma.fst G F).toCatHom, commaLeftPullback G F, ?_⟩
    exact contractible_comma_of_initial G F isInitialBot (h (G.obj ⊥))
  have hcomp : IsWeakEquivalence (classifyingMap (r ⋙ F)) :=
    weak_of_homotopic (classifyingNatTrans (Comma.natTrans (𝟭 B) F)) hp
  exact weak_cancel_left (f := nerveMap r) (g := nerveMap F) hr hcomp

end SmallCategories

section UniverseLift

variable {A B : Type u} [Category.{v} A] [Category.{v} B]

/-- Lifting the objects and morphisms to a common universe leaves the nerve unchanged. -/
private def nerveAsSmall (C : Type u) [Category.{v} C] :
    nerve C ≅ nerve (AsSmall.{0} C) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ x ⋙ AsSmall.up
      invFun := fun x ↦ x ⋙ AsSmall.down
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })
    (fun _ ↦ rfl)

private abbrev smallFunctor (F : A ⥤ B) : AsSmall.{0} A ⥤ AsSmall.{0} B :=
  AsSmall.down ⋙ F ⋙ AsSmall.up

private theorem smallFunctor_naturality (F : A ⥤ B) :
    (nerveAsSmall A).hom ≫ nerveMap (smallFunctor F) = nerveMap F ≫ (nerveAsSmall B).hom := rfl

private theorem weak_of_smallFunctor (F : A ⥤ B)
    (h : IsWeakEquivalence (classifyingMap (smallFunctor F))) :
    IsWeakEquivalence (classifyingMap F) := by
  change IsWeakEquivalence (realization.map (nerveMap F)).hom
  apply weak_cancel_right (g := (nerveAsSmall B).hom) (weak_iso (nerveAsSmall B))
  rw [← smallFunctor_naturality]
  exact weak_comp (weak_iso (nerveAsSmall A)) h

private def costructuredArrowAsSmall (F : A ⥤ B) (b : AsSmall.{0} B) :
    CostructuredArrow (smallFunctor F) b ≌ AsSmall.{0} (CostructuredArrow F (AsSmall.down.obj b)) where
  functor :=
    { obj x := ⟨CostructuredArrow.mk x.hom.down⟩
      map f := ⟨CostructuredArrow.homMk f.left.down (congrArg ULift.down f.w)⟩ }
  inverse :=
    { obj x := CostructuredArrow.mk (Y := AsSmall.up.obj (AsSmall.down.obj x).left)
        ⟨(AsSmall.down.obj x).hom⟩
      map f := CostructuredArrow.homMk ⟨(AsSmall.down.map f).left⟩ (congrArg ULift.up (AsSmall.down.map f).w) }
  unitIso := NatIso.ofComponents (fun x ↦ CostructuredArrow.isoMk (Iso.refl x.left) (by
    change (smallFunctor F).map (𝟙 x.left) ≫ x.hom = x.hom
    rw [CategoryTheory.Functor.map_id, Category.id_comp])) (by
    intro x y f
    apply CostructuredArrow.hom_ext
    change f.left ≫ 𝟙 y.left = 𝟙 x.left ≫ f.left
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun x ↦ AsSmall.up.mapIso
    (CostructuredArrow.isoMk (Iso.refl (AsSmall.down.obj x).left) (by
      change F.map (𝟙 _) ≫ (AsSmall.down.obj x).hom = (AsSmall.down.obj x).hom
      rw [F.map_id, Category.id_comp]))) (by
    intro x y f
    apply ULift.ext
    apply CostructuredArrow.hom_ext
    change (AsSmall.down.map f).left ≫ 𝟙 (AsSmall.down.obj y).left =
      𝟙 (AsSmall.down.obj x).left ≫ (AsSmall.down.map f).left
    rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp x := by
    apply ULift.ext
    apply CostructuredArrow.hom_ext
    exact Category.id_comp (𝟙 (AsSmall.down.obj x.left))

private def structuredArrowAsSmall (F : A ⥤ B) (b : AsSmall.{0} B) :
    StructuredArrow b (smallFunctor F) ≌ AsSmall.{0} (StructuredArrow (AsSmall.down.obj b) F) where
  functor :=
    { obj x := ⟨StructuredArrow.mk x.hom.down⟩
      map f := ⟨StructuredArrow.homMk f.right.down (congrArg ULift.down f.w)⟩ }
  inverse :=
    { obj x := StructuredArrow.mk (Y := AsSmall.up.obj (AsSmall.down.obj x).right)
        ⟨(AsSmall.down.obj x).hom⟩
      map f := StructuredArrow.homMk ⟨(AsSmall.down.map f).right⟩ (congrArg ULift.up (AsSmall.down.map f).w) }
  unitIso := NatIso.ofComponents (fun x ↦ StructuredArrow.isoMk (Iso.refl x.right) (by
    change x.hom ≫ (smallFunctor F).map (𝟙 x.right) = x.hom
    rw [CategoryTheory.Functor.map_id, Category.comp_id])) (by
    intro x y f
    apply StructuredArrow.hom_ext
    change f.right ≫ 𝟙 y.right = 𝟙 x.right ≫ f.right
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun x ↦ AsSmall.up.mapIso
    (StructuredArrow.isoMk (Iso.refl (AsSmall.down.obj x).right) (by
      change (AsSmall.down.obj x).hom ≫ F.map (𝟙 _) = (AsSmall.down.obj x).hom
      rw [F.map_id, Category.comp_id]))) (by
    intro x y f
    apply ULift.ext
    apply StructuredArrow.hom_ext
    change (AsSmall.down.map f).right ≫ 𝟙 (AsSmall.down.obj y).right =
      𝟙 (AsSmall.down.obj x).right ≫ (AsSmall.down.map f).right
    rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp x := by
    apply ULift.ext
    apply StructuredArrow.hom_ext
    exact Category.id_comp (𝟙 (AsSmall.down.obj x.right))

private theorem contractible_of_categoryEquivalence {C D : Type u} [Category.{v} C]
    [Category.{v} D] (e : C ≌ D)
    (h : ContractibleSpace (classifyingSpace.obj (Cat.of D))) :
    ContractibleSpace (classifyingSpace.obj (Cat.of C)) := by
  let := h
  obtain ⟨f, hl, hr⟩ := KTheoryFoundations.Topology.classifyingEquivalence e
  exact (ContinuousMap.HomotopyEquiv.mk (classifyingMap e.functor) f hl hr).contractibleSpace

/-- Quillen's Theorem A for `F ↓ b`. -/
theorem costructuredArrowCriterion : QuillenASpec.costructuredArrowCriterion.{u,v} := by
  intro A B _ _ F h
  apply weak_of_smallFunctor F
  apply costructuredArrowCriterionSmall
  intro b
  let : ContractibleSpace (realization.obj (nerve (CostructuredArrow F (AsSmall.down.obj b)))) :=
    h (AsSmall.down.obj b)
  refine contractible_of_categoryEquivalence (costructuredArrowAsSmall F b) ?_
  exact (TopCat.homeoOfIso (realization.mapIso (nerveAsSmall _))).symm.contractibleSpace

/-- Quillen's Theorem A for `b ↓ F`. -/
theorem structuredArrowCriterion : QuillenASpec.structuredArrowCriterion.{u,v} := by
  intro A B _ _ F h
  apply weak_of_smallFunctor F
  apply structuredArrowCriterionSmall
  intro b
  let : ContractibleSpace (realization.obj (nerve (StructuredArrow (AsSmall.down.obj b) F))) :=
    h (AsSmall.down.obj b)
  refine contractible_of_categoryEquivalence (structuredArrowAsSmall F b) ?_
  exact (TopCat.homeoOfIso (realization.mapIso (nerveAsSmall _))).symm.contractibleSpace

/-- Quillen's Theorem A for weakly contractible classifying spaces of `F ↓ b`. -/
theorem weakCostructuredArrowCriterion : QuillenASpec.weakCostructuredArrowCriterion.{u,v} := by
  intro A B _ _ F h
  exact costructuredArrowCriterion F (fun b ↦ contractible_of_weaklyContractible (h b))

/-- Quillen's Theorem A for weakly contractible classifying spaces of `b ↓ F`. -/
theorem weakStructuredArrowCriterion : QuillenASpec.weakStructuredArrowCriterion.{u,v} := by
  intro A B _ _ F h
  exact structuredArrowCriterion F (fun b ↦ contractible_of_weaklyContractible (h b))

end UniverseLift

end KTheoryFoundations.QuillenA

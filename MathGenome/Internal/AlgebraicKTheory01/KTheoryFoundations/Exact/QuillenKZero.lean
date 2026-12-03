import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ExactRelationGroup
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EdgePresentation
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKZero
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.GroupTheory.Subgroup.Centralizer
import Batteries.Tactic.OpenPrivate

/-! The relation group of an exact category as the fundamental group of its Q-space. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject unitInterval

universe u v

namespace KTheoryFoundations.QuillenKZero

set_option backward.isDefEq.respectTransparency false

open Specs.C04 (treeSpan objectSpan treeArrow objectArrow)
open EdgePresentationSpec (nerveEndpoints nerveRelators)

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

local instance : EssentiallySmall.{max u v} E := essentiallySmallSelf.{0} E

variable (A : ExactStructure E)

private abbrev Q := QuillenCategory A
private abbrev root : Q A := Specs.C04.qZero A
private abbrev K₀ := ExactKZero.{max u v} A

private abbrev Arrows := Σ X Y : Q A, X ⟶ Y

private def tree : Set (Arrows A) :=
  {a | ∃ X : Q A, X ≠ root A ∧ a = ⟨root A, X, treeArrow A X⟩}

private theorem tree_spanning : (nerveEndpoints (Q A)).IsSpanningTree (tree A) := by
  let d := nerveEndpoints (Q A)
  have hs : d.support (tree A) = SimpleGraph.starGraph (root A) := by
    ext x y
    rw [SimpleGraph.starGraph_adj]
    change (x ≠ y ∧ (∃ e ∈ tree A, (d.source e = x ∧ d.target e = y) ∨
      (d.source e = y ∧ d.target e = x))) ↔ _
    apply and_congr_right
    intro hxy
    constructor
    · rintro ⟨_, ⟨z, _, rfl⟩, ⟨hx, _⟩ | ⟨hy, _⟩⟩
      · exact Or.inl hx.symm
      · exact Or.inr hy.symm
    · rintro (rfl | rfl)
      · exact ⟨_, ⟨y, hxy.symm, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, ⟨x, hxy, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨⟨?_, ?_, hs ▸ SimpleGraph.isAcyclic_starGraph (root A)⟩,
    hs ▸ SimpleGraph.connected_starGraph (root A)⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact hX.symm
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ h
    change s(root A, X) = s(root A, Y) at h
    obtain rfl : X = Y := Sym2.congr_right.mp h
    rfl

private abbrev relators := nerveRelators (Q A) (tree A)
private abbrev Presentation := PresentedGroup (relators A)

private def label {X Y : Q A} (f : X ⟶ Y) : Presentation A :=
  PresentedGroup.of ⟨X, Y, f⟩

private theorem label_id (X : Q A) : label A (𝟙 X) = 1 :=
  PresentedGroup.one_of_mem (Or.inl (Or.inr ⟨X, rfl⟩))

private theorem label_comp {X Y Z : Q A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    label A (f ≫ g) = label A g * label A f := by
  have h : FreeGroup.of (⟨Y, Z, g⟩ : Arrows A) * FreeGroup.of ⟨X, Y, f⟩ *
      (FreeGroup.of ⟨X, Z, f ≫ g⟩)⁻¹ ∈ relators A :=
    Or.inr ⟨X, Y, Z, f, g, rfl⟩
  exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem h).symm.trans (map_mul _ _ _)

private theorem treeArrow_root : treeArrow A (root A) = 𝟙 (root A) := by
  rw [QuillenCategory.id_eq_ofSpan]
  apply QuillenCategory.ofSpan_eq_iff.mpr
  exact ⟨Iso.refl _, by simp [treeSpan], (A.isZero_zeroObject).eq_of_src _ _⟩

private theorem label_tree (X : Q A) : label A (treeArrow A X) = 1 := by
  by_cases h : X = root A
  · subst X
    rw [treeArrow_root, label_id]
  · exact PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨_, ⟨_, h, rfl⟩, rfl⟩))

private abbrev obj (X : E) : Q A := ⟨X⟩

private def lambda (X : E) : Presentation A :=
  label A (objectArrow A (obj A X))

private def monoSpan {X Y : E} {i : X ⟶ Y} (hi : A.AdmissibleMono i) :
    QuillenCategory.Span A X Y := ⟨X, 𝟙 X, i, A.admissibleEpi_id X, hi⟩

private def monoArrow {X Y : Q A} {i : X.obj ⟶ Y.obj} (hi : A.AdmissibleMono i) : X ⟶ Y :=
  QuillenCategory.ofSpan (monoSpan A hi)

private def epiArrow {X Y : Q A} {p : Y.obj ⟶ X.obj} (hp : A.AdmissibleEpi p) : X ⟶ Y :=
  QuillenCategory.ofSpan (QuillenCategory.epiSpan hp)

private theorem tree_comp_mono {X Y : Q A} {i : X.obj ⟶ Y.obj} (hi : A.AdmissibleMono i) :
    treeArrow A X ≫ monoArrow A hi = treeArrow A Y := by
  change QuillenCategory.ofSpan (treeSpan A X.obj) ≫
    QuillenCategory.ofSpan (monoSpan A hi) = _
  rw [QuillenCategory.comp_of_pullback (X := root A) (Y := X) (Z := Y)
    (treeSpan A X.obj) (monoSpan A hi)
    (IsPullback.of_id_fst (f := (0 : Specs.C01.zeroObjectValue A ⟶ X.obj)))]
  apply QuillenCategory.ofSpan_eq_iff.mpr
  exact ⟨Iso.refl _, by simp [QuillenCategory.spanOfPullback, treeSpan],
    by simp [QuillenCategory.spanOfPullback, monoSpan, treeSpan]⟩

private theorem label_mono {X Y : Q A} {i : X.obj ⟶ Y.obj} (hi : A.AdmissibleMono i) :
    label A (monoArrow A hi) = 1 := by
  simpa only [label_tree, mul_one] using
    (label_comp A (treeArrow A X) (monoArrow A hi)).symm.trans
      (congrArg (label A) (tree_comp_mono A hi) |>.trans (label_tree A Y))

private theorem object_comp_epi {X Y : Q A} {p : Y.obj ⟶ X.obj} (hp : A.AdmissibleEpi p) :
    objectArrow A X ≫ epiArrow A hp = objectArrow A Y := by
  change QuillenCategory.ofSpan (objectSpan A X.obj) ≫
    QuillenCategory.ofSpan (QuillenCategory.epiSpan hp) = _
  rw [QuillenCategory.comp_of_pullback (X := root A) (Y := X) (Z := Y)
    (objectSpan A X.obj) (QuillenCategory.epiSpan hp) (IsPullback.of_id_snd (f := p))]
  apply QuillenCategory.ofSpan_eq_iff.mpr
  exact ⟨Iso.refl _, by simp [QuillenCategory.spanOfPullback, objectSpan],
    by simp [QuillenCategory.spanOfPullback, QuillenCategory.epiSpan, objectSpan]⟩

private theorem span_factor {X Y : Q A} (S : QuillenCategory.Span A X.obj Y.obj) :
    epiArrow A (Y := obj A S.apex) S.wl ≫ monoArrow A S.wr = QuillenCategory.ofSpan S := by
  change QuillenCategory.ofSpan (X := X) (Y := obj A S.apex)
      (QuillenCategory.epiSpan (A := A) (p := S.l) (show A.AdmissibleEpi S.l from S.wl)) ≫
    QuillenCategory.ofSpan (X := obj A S.apex) (Y := Y)
      (monoSpan A (i := S.r) (show A.AdmissibleMono S.r from S.wr)) = _
  rw [QuillenCategory.comp_of_pullback _ _ (IsPullback.of_id_fst (f := 𝟙 S.apex))]
  apply QuillenCategory.ofSpan_eq_iff.mpr
  exact ⟨Iso.refl _, by simp [QuillenCategory.spanOfPullback, QuillenCategory.epiSpan, Category.id_comp],
    by simp [QuillenCategory.spanOfPullback, monoSpan, Category.id_comp]⟩

/-- A kernel fork is a pullback against the map out of the zero object. -/
private theorem kernelSquare {K X Y : E} {k : K ⟶ X} {p : X ⟶ Y}
    {w : k ≫ p = 0} (L : IsLimit (KernelFork.ofι k w)) :
    IsPullback k (0 : K ⟶ Specs.C01.zeroObjectValue A) p (0 : Specs.C01.zeroObjectValue A ⟶ Y) := by
  refine IsPullback.mk' (by simp [w]) (fun T a b h _ => Fork.IsLimit.hom_ext L h) ?_
  intro T f g h
  have hf : f ≫ p = 0 := by simpa using h
  exact ⟨L.lift (KernelFork.ofι f hf), L.fac _ WalkingParallelPair.zero,
    A.isZero_zeroObject.eq_of_tgt _ _⟩

private def kernelOfSquare {K X Y : E} {k : K ⟶ X} {p : X ⟶ Y}
    (sq : IsPullback k (0 : K ⟶ Specs.C01.zeroObjectValue A) p (0 : Specs.C01.zeroObjectValue A ⟶ Y))
    {w : k ≫ p = 0} : IsLimit (KernelFork.ofι k w) :=
  KernelFork.IsLimit.ofι k w (fun f h => sq.lift f 0 (by simpa using h))
    (fun f h => sq.lift_fst f 0 _) (fun _ _ m hm =>
      sq.hom_ext (hm.trans (sq.lift_fst _ _ _).symm) (A.isZero_zeroObject.eq_of_tgt _ _))

private theorem label_epi_of_kernel {X Y : Q A} {p : Y.obj ⟶ X.obj}
    (hp : A.AdmissibleEpi p) {K : E} {k : K ⟶ Y.obj} {w : k ≫ p = 0}
    (L : IsLimit (KernelFork.ofι k w)) :
    label A (epiArrow A hp) = lambda A K := by
  let S := ShortComplex.mk k p w
  have hi := A.admissibleMono_f (A.conflation_of_isKernel (S := S) hp L)
  have he : treeArrow A X ≫ epiArrow A hp =
      objectArrow A (obj A K) ≫ monoArrow A (X := obj A K) hi := by
    change QuillenCategory.ofSpan (treeSpan A X.obj) ≫
      QuillenCategory.ofSpan (QuillenCategory.epiSpan hp) = _
    rw [QuillenCategory.comp_of_pullback (X := root A) (Y := X) (Z := Y)
      (treeSpan A X.obj) (QuillenCategory.epiSpan hp) (kernelSquare A L).flip]
    rw [show objectArrow A (obj A K) ≫ monoArrow A (X := obj A K) hi =
        QuillenCategory.ofSpan (X := root A) (Y := Y)
          ⟨K, 0, k, (objectSpan A K).wl, hi⟩ from
      span_factor A ⟨K, 0, k, (objectSpan A K).wl, hi⟩]
    apply QuillenCategory.ofSpan_eq_iff.mpr
    exact ⟨Iso.refl _, by simp [QuillenCategory.spanOfPullback, treeSpan],
      by simp [QuillenCategory.spanOfPullback, QuillenCategory.epiSpan, Category.id_comp]⟩
  simpa only [lambda, label_comp, label_tree, label_mono, mul_one, one_mul] using
    congrArg (label A) he

private theorem label_span_of_kernel {X Y : Q A} (S : QuillenCategory.Span A X.obj Y.obj)
    {K : E} {k : K ⟶ S.apex} {w : k ≫ S.l = 0} (L : IsLimit (KernelFork.ofι k w)) :
    label A (QuillenCategory.ofSpan (X := X) (Y := Y) S) = lambda A K := by
  rw [← span_factor A S, label_comp, label_mono, one_mul, label_epi_of_kernel A _ L]

private theorem lambda_conflation {S : ShortComplex E} (hS : A.IsConflation S) :
    lambda A S.X₂ = lambda A S.X₁ * lambda A S.X₃ := by
  have h := congrArg (label A) (object_comp_epi A (X := obj A S.X₃) (Y := obj A S.X₂)
    (A.admissibleEpi_g hS))
  rw [label_comp, label_epi_of_kernel A _ (A.fIsKernel hS)] at h
  exact h.symm

private theorem lambda_iso {X Y : E} (e : X ≅ Y) : lambda A X = lambda A Y := by
  let hi : A.AdmissibleMono e.hom := (Specs.C03.isoSpanValue A e).wr
  have h : objectArrow A (obj A X) ≫ monoArrow A (X := obj A X) (Y := obj A Y) hi =
      objectArrow A (obj A Y) := by
    refine (span_factor A (X := root A) (Y := obj A Y)
      ⟨X, 0, e.hom, (objectSpan A X).wl, hi⟩).trans ?_
    apply QuillenCategory.ofSpan_eq_iff.mpr
    exact ⟨e, by simp [objectSpan], by simp [objectSpan]⟩
  simpa only [lambda, label_comp, label_mono, one_mul] using congrArg (label A) h

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private theorem lambda_commute (X Y : E) : Commute (lambda A X) (lambda A Y) := by
  have h₁ := lambda_conflation A (A.biprod_isConflation X Y)
  have h₂ := lambda_conflation A (A.biprod_isConflation Y X)
  exact h₁.symm.trans ((lambda_iso A (biprod.braiding X Y)).trans h₂)

private theorem label_commutative (x y : Presentation A) : x * y = y * x := by
  have hc := Subgroup.isMulCommutative_closure
    (k := Set.range (fun a : Arrows A => PresentedGroup.of (rels := relators A) a)) (by
      rintro _ ⟨⟨X,Y,f⟩,rfl⟩ _ ⟨⟨U,V,g⟩,rfl⟩ _
      obtain ⟨S,rfl⟩ := QuillenCategory.exists_span f
      obtain ⟨T,rfl⟩ := QuillenCategory.exists_span g
      obtain ⟨K,k,w,hk⟩ := S.wl
      obtain ⟨J,l,z,hl⟩ := T.wl
      change Commute (label A (QuillenCategory.ofSpan S)) (label A (QuillenCategory.ofSpan T))
      rw [label_span_of_kernel A S (A.fIsKernel hk), label_span_of_kernel A T (A.fIsKernel hl)]
      exact lambda_commute A K J)
  rw [PresentedGroup.closure_range_of] at hc
  let := hc
  exact setLike_mul_comm (s := (⊤ : Subgroup (Presentation A))) (a := x) (b := y) trivial trivial

private theorem ofObj_zero : ExactKZero.ofObj.{max u v} A (Specs.C01.zeroObjectValue A) = 0 := by
  have h := ExactKZero.ofObj_conflation.{max u v} A
    (A.split_isConflation (S := ShortComplex.mk (𝟙 A.zeroObject) (0 : A.zeroObject ⟶ A.zeroObject)
      (by simp)) ⟨ShortComplex.Splitting.ofIsIsoOfIsZero _ (by dsimp; infer_instance)
        A.isZero_zeroObject⟩)
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private def kernelClass {X Y : E} {p : X ⟶ Y} (hp : A.AdmissibleEpi p) : K₀ A :=
  ExactKZero.ofObj A (Classical.choose hp)

private theorem kernelClass_eq {X Y : E} {p : X ⟶ Y} (hp : A.AdmissibleEpi p)
    {K : E} {k : K ⟶ X} {w : k ≫ p = 0} (L : IsLimit (KernelFork.ofι k w)) :
    kernelClass A hp = ExactKZero.ofObj A K := by
  obtain ⟨l, z, hl⟩ := Classical.choose_spec hp
  exact ExactKZero.ofObj_iso A ((A.fIsKernel hl).conePointUniqueUpToIso L)

private theorem kernelClass_id (X : E) : kernelClass A (A.admissibleEpi_id X) = 0 := by
  let C := ShortComplex.mk (0 : A.zeroObject ⟶ X) (𝟙 X) (by simp)
  have h : IsLimit (KernelFork.ofι C.f C.zero) :=
    (ShortComplex.Splitting.ofIsZeroOfIsIso C A.isZero_zeroObject
      (by dsimp [C]; infer_instance)).fIsKernel
  exact (kernelClass_eq A _ h).trans (ofObj_zero A)

private theorem kernelClass_zero (X : E) :
    kernelClass A (objectSpan A X).wl = ExactKZero.ofObj A X :=
  kernelClass_eq A _ (KernelFork.IsLimit.ofId _ rfl)

private theorem kernelClass_congr {X Y Z : E} {p : X ⟶ Z} {q : Y ⟶ Z}
    (hp : A.AdmissibleEpi p) (hq : A.AdmissibleEpi q)
    (e : X ≅ Y) (h : e.hom ≫ q = p) : kernelClass A hp = kernelClass A hq := by
  have hp' := hp
  obtain ⟨K,k,w,hK⟩ := hp'
  have sq : IsPullback e.hom p q (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simpa using h⟩
  have s := (kernelSquare A (A.fIsKernel hK)).paste_horiz sq
  have s' : IsPullback (k ≫ e.hom) (0 : K ⟶ Specs.C01.zeroObjectValue A) q 0 := by
    simpa only [Category.comp_id] using s
  exact (kernelClass_eq A hp (A.fIsKernel hK)).trans
    (kernelClass_eq A hq (w := by simpa using s'.w) (kernelOfSquare A s')).symm

private def edgeClass {X Y : Q A} (f : X ⟶ Y) : K₀ A :=
  Quotient.liftOn f (fun S => kernelClass A S.wl) (by
    intro S T h
    obtain ⟨e, hl, _⟩ := QuillenCategory.ofSpan_eq_iff.mp
      (show QuillenCategory.ofSpan (X := X) (Y := Y) S = QuillenCategory.ofSpan T from
        Quotient.sound h)
    exact kernelClass_congr A S.wl T.wl e hl)

private theorem edgeClass_span {X Y : Q A} (S : QuillenCategory.Span A X.obj Y.obj) :
    edgeClass A (QuillenCategory.ofSpan (X := X) (Y := Y) S) = kernelClass A S.wl := rfl

private theorem edgeClass_id (X : Q A) : edgeClass A (𝟙 X) = 0 :=
  kernelClass_id A X.obj

private theorem edgeClass_tree (X : Q A) : edgeClass A (treeArrow A X) = 0 :=
  kernelClass_id A (root A).obj

private theorem edgeClass_object (X : E) :
    edgeClass A (objectArrow A (obj A X)) = ExactKZero.ofObj A X :=
  kernelClass_zero A X

/-- The kernels of the two left legs and the composite left leg form a conflation. -/
private theorem kernelClass_pullback {X Y U V P : E} {p : U ⟶ X} {q : V ⟶ Y}
    {i : U ⟶ Y} {a : P ⟶ U} {b : P ⟶ V}
    (hp : A.AdmissibleEpi p) (hq : A.AdmissibleEpi q) (sq : IsPullback a b i q)
    (ha : A.AdmissibleEpi (a ≫ p)) :
    kernelClass A ha = kernelClass A hq + kernelClass A hp := by
  have hp' := hp
  obtain ⟨K,k,w,hK⟩ := hp'
  have hq' := hq
  obtain ⟨L,l,z,hL⟩ := hq'
  have ha' : A.AdmissibleEpi a := A.admissibleEpi_of_isPullback hq sq.flip
  obtain ⟨M,d,c,sm,hc⟩ := A.admissibleEpi_pullback ha' k
  have sd : IsPullback d (0 : M ⟶ Specs.C01.zeroObjectValue A) (a ≫ p) 0 := by
    simpa only [comp_zero] using sm.paste_vert (kernelSquare A (A.fIsKernel hK))
  have sl := kernelSquare A (A.fIsKernel hL)
  have sl' : IsPullback l (0 : L ⟶ Specs.C01.zeroObjectValue A) q
      ((0 : Specs.C01.zeroObjectValue A ⟶ U) ≫ i) := by simpa only [zero_comp] using sl
  have sa := sl'.of_right' sq.flip
  let j := sq.flip.lift l ((0 : L ⟶ Specs.C01.zeroObjectValue A) ≫ 0)
    (by rw [Category.assoc, sl'.w])
  have sj : IsPullback j (0 : L ⟶ Specs.C01.zeroObjectValue A) a
      ((0 : Specs.C01.zeroObjectValue A ⟶ K) ≫ k) := by
    rw [zero_comp]
    exact sa
  have sc := sj.of_right' sm
  have wc : _ ≫ c = 0 := sc.w.trans (by simp)
  have hC := A.conflation_of_isKernel
    (S := ShortComplex.mk _ c wc) hc (kernelOfSquare A sc)
  rw [kernelClass_eq A ha (w := by simpa using sd.w) (kernelOfSquare A sd),
    kernelClass_eq A hq (A.fIsKernel hL), kernelClass_eq A hp (A.fIsKernel hK)]
  exact ExactKZero.ofObj_conflation A hC

private theorem edgeClass_comp {X Y Z : Q A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    edgeClass A (f ≫ g) = edgeClass A g + edgeClass A f := by
  obtain ⟨S,rfl⟩ := QuillenCategory.exists_span f
  obtain ⟨T,rfl⟩ := QuillenCategory.exists_span g
  let := A.hasPullback T.wl S.r
  have sq := (IsPullback.of_hasPullback T.l S.r).flip
  rw [QuillenCategory.comp_of_pullback S T sq, edgeClass_span, edgeClass_span, edgeClass_span]
  exact kernelClass_pullback A S.wl T.wl sq _

private def toRelation : Presentation A →* Multiplicative (K₀ A) :=
  PresentedGroup.toGroup (f := fun a : Arrows A => Multiplicative.ofAdd (edgeClass A a.2.2))
    (by
      rintro _ ((⟨_,⟨X,_,rfl⟩,rfl⟩ | ⟨X,rfl⟩) | ⟨X,Y,Z,f,g,rfl⟩)
      · rw [FreeGroup.lift_apply_of]
        exact congrArg Multiplicative.ofAdd (edgeClass_tree A X)
      · rw [FreeGroup.lift_apply_of]
        exact congrArg Multiplicative.ofAdd (edgeClass_id A X)
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, edgeClass_comp]
        exact mul_inv_cancel (G := Multiplicative (K₀ A))
          (Multiplicative.ofAdd (edgeClass A g + edgeClass A f)))

private theorem toRelation_label {X Y : Q A} (f : X ⟶ Y) :
    toRelation A (label A f) = Multiplicative.ofAdd (edgeClass A f) :=
  PresentedGroup.toGroup.of _

open ExactKZeroPresentation in
private def fromRelation : Multiplicative (K₀ A) →* Presentation A := by
  letI : CommGroup (Presentation A) :=
    { (inferInstance : Group (Presentation A)) with mul_comm := label_commutative A }
  let fn : ObjectClasses.{max u v} E → Additive (Presentation A) :=
    fun c => Additive.ofMul (lambda A ((fromSkeleton E).obj ((equivShrink (Skeleton E)).symm c)))
  have gen (X : E) : fn (objectClass X) = Additive.ofMul (lambda A X) := by
    change Additive.ofMul (lambda A ((fromSkeleton E).obj
      ((equivShrink (Skeleton E)).symm (equivShrink (Skeleton E) (toSkeleton X))))) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg Additive.ofMul (lambda_iso A ((skeletonEquivalence E).counitIso.app X))
  let hom := FreeAbelianGroup.lift fn
  have hg (X : E) : hom (generator X) = Additive.ofMul (lambda A X) :=
    (FreeAbelianGroup.lift_apply_of _ _).trans (gen X)
  exact (QuotientAddGroup.lift (relations.{max u v} A) hom (by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨S,hS,rfl⟩
    change hom (relator S) = 0
    rw [relator, map_sub, map_sub, hg, hg, hg]
    change lambda A S.X₂ * (lambda A S.X₁)⁻¹ * (lambda A S.X₃)⁻¹ = 1
    rw [lambda_conflation A hS, mul_comm (lambda A S.X₁) (lambda A S.X₃)]
    simp [mul_assoc])).toMultiplicativeLeft

open ExactKZeroPresentation in
private theorem fromRelation_ofObj (X : E) :
    fromRelation A (Multiplicative.ofAdd (ExactKZero.ofObj A X)) = lambda A X := by
  change lambda A ((fromSkeleton E).obj
    ((equivShrink (Skeleton E)).symm (equivShrink (Skeleton E) (toSkeleton X)))) = _
  rw [Equiv.symm_apply_apply]
  exact lambda_iso A ((skeletonEquivalence E).counitIso.app X)

private def relationPresentation : Multiplicative (K₀ A) ≃* Presentation A :=
  MonoidHom.toMulEquiv (fromRelation A) (toRelation A)
    (by
      apply MonoidHom.toAdditive.injective
      apply ExactKZero.hom_ext A
      intro X
      change (toRelation A (fromRelation A (Multiplicative.ofAdd (ExactKZero.ofObj A X)))).toAdd = _
      rw [fromRelation_ofObj, lambda, toRelation_label, edgeClass_object]
      rfl)
    (by
      apply PresentedGroup.ext
      rintro ⟨X,Y,f⟩
      obtain ⟨S,rfl⟩ := QuillenCategory.exists_span f
      obtain ⟨K,k,w,hK⟩ := S.wl
      change fromRelation A (toRelation A (label A (QuillenCategory.ofSpan S))) = _
      rw [toRelation_label, edgeClass_span, kernelClass_eq A _ (A.fIsKernel hK), fromRelation_ofObj]
      exact (label_span_of_kernel A S (A.fIsKernel hK)).symm)

section Realization

open QuillenKSpace (BQ zeroVertex KGroup)
open KTheoryFoundations.Topology (classifyingVertex classifyingEdge)

private abbrev Pi := FundamentalGroup (BQ A) (classifyingVertex (root A))

private theorem realizedPresentation_exists :
    ∃ (p : ∀ X : Q A, Path (classifyingVertex (root A)) (classifyingVertex X))
      (e : Presentation A ≃* Pi A),
      ∀ (X Y : Q A) (f : X ⟶ Y), e (label A f) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((p X).trans (classifyingEdge f)).trans (p Y).symm)) := by
  obtain ⟨p,e,_,he⟩ := KTheoryFoundations.Topology.nerveEdgePresentation
    (Q A) (root A) (tree A) (tree_spanning A)
  refine ⟨p,e,?_⟩
  intro X Y f
  obtain ⟨q,hq,heq⟩ := he X Y f
  have he' : q = classifyingEdge f := Path.ext (funext hq)
  rw [he'] at heq
  exact heq

private def treePaths : ∀ X : Q A, Path (classifyingVertex (root A)) (classifyingVertex X) :=
  (realizedPresentation_exists A).choose

private def realizePresentation : Presentation A ≃* Pi A :=
  (realizedPresentation_exists A).choose_spec.choose

private theorem realize_label {X Y : Q A} (f : X ⟶ Y) :
    realizePresentation A (label A f) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((treePaths A X).trans (classifyingEdge f)).trans (treePaths A Y).symm)) :=
  (realizedPresentation_exists A).choose_spec.choose_spec X Y f

private theorem pi_commutative (x y : Pi A) : x * y = y * x := by
  obtain ⟨a,rfl⟩ := (realizePresentation A).surjective x
  obtain ⟨b,rfl⟩ := (realizePresentation A).surjective y
  rw [← map_mul, ← map_mul, label_commutative A a b]

/-- The difference of two parallel edges starting at zero is their two-edge loop.
The auxiliary path at the root contributes a conjugation, which is trivial here. -/
private theorem realize_parallel {Y : Q A} (f g : root A ⟶ Y) :
    realizePresentation A ((label A g)⁻¹ * label A f) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((classifyingEdge f).trans (classifyingEdge g).symm)) := by
  let p := treePaths A (root A)
  let q := treePaths A Y
  let a := classifyingEdge f
  let b := classifyingEdge g
  let P := Path.Homotopic.Quotient.mk p
  let L := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (a.trans b.symm))
  have h : realizePresentation A ((label A g)⁻¹ * label A f) =
      FundamentalGroup.fromPath P.symm * L * FundamentalGroup.fromPath P := by
    rw [map_mul, map_inv, realize_label, realize_label]
    change FundamentalGroup.fromPath
        ((Path.Homotopic.Quotient.mk ((p.trans a).trans q.symm)).trans
          (Path.Homotopic.Quotient.mk ((p.trans b).trans q.symm)).symm) = _
    -- The reverse edge is traversed after the positive edge in the loop.
    rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.trans_symm, Path.symm_symm]
    simp only [L, P, FundamentalGroup.mul_def, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q).symm
        (Path.Homotopic.Quotient.mk q), Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [h, pi_commutative A (FundamentalGroup.fromPath P.symm) L, mul_assoc]
  change L * ((FundamentalGroup.fromPath P)⁻¹ * FundamentalGroup.fromPath P) = L
  simp

/-- The isomorphism from the exact Grothendieck group to degree zero. -/
private def kZeroIso : Multiplicative (K₀ A) ≃* KGroup A 0 :=
  (relationPresentation A).trans
    ((realizePresentation A).trans (Topology.piOneIso (zeroVertex A)).symm)

private theorem kZeroIso_ofObj (X : E) :
    Topology.piOneIso (zeroVertex A) (kZeroIso A (Multiplicative.ofAdd (ExactKZero.ofObj A X))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((classifyingEdge (objectArrow A (obj A X))).trans
          (classifyingEdge (treeArrow A (obj A X))).symm)) := by
  change Topology.piOneIso (zeroVertex A) ((Topology.piOneIso (zeroVertex A)).symm
    (realizePresentation A (fromRelation A (Multiplicative.ofAdd (ExactKZero.ofObj A X))))) = _
  rw [MulEquiv.apply_symm_apply, fromRelation_ofObj, ← realize_parallel, label_tree]
  simp [lambda]

private theorem kZeroIso_inverse_parallel {Y : Q A} (f g : root A ⟶ Y) :
    (kZeroIso A).symm ((Topology.piOneIso (zeroVertex A)).symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((classifyingEdge f).trans (classifyingEdge g).symm)))) =
      Multiplicative.ofAdd (edgeClass A f - edgeClass A g) := by
  rw [← realize_parallel]
  change toRelation A ((realizePresentation A).symm
    (Topology.piOneIso (zeroVertex A) ((Topology.piOneIso (zeroVertex A)).symm
      (realizePresentation A _)))) = _
  rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply, map_mul, map_inv,
    toRelation_label, toRelation_label]
  exact congrArg Multiplicative.ofAdd (sub_eq_neg_add _ _).symm

end Realization

section Naturality

open KTheoryFoundations.Topology (classifyingVertex classifyingEdge)
open QuillenKSpace (KGroup zeroVertex)
open private piOneIso_map from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

private theorem classifyingEdge_map_apply {C D : Type u} [Category.{v} C] [Category.{v} D]
    (G : C ⥤ D) {x y : C} (f : x ⟶ y) (t : I) :
    (Topology.classifyingSpace.map G.toCatHom).hom (classifyingEdge f t) =
      classifyingEdge (G.map f) t := by
  change Topology.realization.map (nerveMap G)
    ((SSet.stdSimplex.toTopObjIsoI.inv ≫ Topology.realization.map
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))) (ULift.up t)) = _
  rw [← TopCat.comp_app, Category.assoc, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp,
    nerveMap_app_mk₁]
  rfl

private theorem map_parallel_loop {C D : Type u} [Category.{v} C] [Category.{v} D]
    (G : C ⥤ D) {r x : C} {s : D} (h : G.obj r = s) (f g : r ⟶ x)
    (m : C(Topology.classifyingSpace.obj (Cat.of C), Topology.classifyingSpace.obj (Cat.of D)))
    (hm : m = (Topology.classifyingSpace.map G.toCatHom).hom)
    (hp : m (classifyingVertex r) = classifyingVertex s) :
    FundamentalGroup.mapOfEq m hp (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((classifyingEdge f).trans (classifyingEdge g).symm))) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((classifyingEdge (eqToHom h.symm ≫ G.map f)).trans
        (classifyingEdge (eqToHom h.symm ≫ G.map g)).symm)) := by
  subst m
  subst s
  simp only [eqToHom_refl, Category.id_comp]
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((((classifyingEdge f).trans (classifyingEdge g).symm).map _).cast hp.symm hp.symm)) = _
  apply congrArg (fun p : Path (classifyingVertex (G.obj r)) (classifyingVertex (G.obj r)) =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
  rw [Path.map_trans, ← Path.map_symm, Path.cast_trans _ _ hp.symm
    (Topology.basedClassifyingMap G x).point.symm hp.symm, Path.cast_symm]
  have mapEdge (k : r ⟶ x) :
      ((classifyingEdge k).map (Topology.classifyingSpace.map G.toCatHom).hom.continuous).cast
        hp.symm (Topology.basedClassifyingMap G x).point.symm = classifyingEdge (G.map k) :=
    Path.ext (funext (classifyingEdge_map_apply G k))
  rw [mapEdge, mapEdge]

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
  {A} {B : ExactStructure D} {F : E ⥤ D} {hF : A.IsExactFunctor B F}

private theorem edgeClass_heq {X Y X' Y' : Q B} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hx : X = X') (hy : Y = Y') (h : HEq f g) : edgeClass B f = edgeClass B g := by
  cases hx
  cases hy
  cases eq_of_heq h
  rfl

private theorem edgeClass_induced (a : Specs.C04.PointedQAction A B F hF)
    {X Y : Q A} (f : X ⟶ Y) :
    edgeClass B (a.underlying.map f) = ExactKZero.map A B F hF (edgeClass A f) := by
  obtain ⟨S,rfl⟩ := QuillenCategory.exists_span f
  have he := edgeClass_heq (B := B) (a.underlying_induced.1 X) (a.underlying_induced.1 Y)
    (a.underlying_induced.2 S)
  refine he.trans ?_
  obtain ⟨K,k,w,hK⟩ := S.wl
  let T := ShortComplex.mk k S.l w
  let := hF.additive
  have hMapped : B.IsConflation (T.map F) := hF.map_conflation hK
  change kernelClass B (Specs.C03.mapSpanValue hF S).wl =
    ExactKZero.map A B F hF (kernelClass A S.wl)
  rw [kernelClass_eq A _ (A.fIsKernel hK), ExactKZero.map_ofObj]
  exact kernelClass_eq B _ (B.fIsKernel hMapped)

private theorem edgeClass_pointed_difference (a : Specs.C04.PointedQAction A B F hF)
    {X Y : Q A} (f g : X ⟶ Y) :
    edgeClass B (a.pointed.map f) - edgeClass B (a.pointed.map g) =
      ExactKZero.map A B F hF (edgeClass A f - edgeClass A g) := by
  have h (k : X ⟶ Y) := congrArg (edgeClass B) (a.comparison.hom.naturality k)
  simp only [edgeClass_comp, edgeClass_induced a] at h
  rw [map_sub]
  calc
    _ = (edgeClass B (a.pointed.map f) + edgeClass B (a.comparison.hom.app X)) -
        (edgeClass B (a.pointed.map g) + edgeClass B (a.comparison.hom.app X)) := by abel
    _ = (edgeClass B (a.comparison.hom.app Y) + ExactKZero.map A B F hF (edgeClass A f)) -
        (edgeClass B (a.comparison.hom.app Y) + ExactKZero.map A B F hF (edgeClass A g)) :=
      congrArg₂ (· - ·) (h f).symm (h g).symm
    _ = _ := by abel

private theorem edgeClass_transport {X X' Y : Q B} (h : X = X') (f : X ⟶ Y) :
    edgeClass B (eqToHom h.symm ≫ f) = edgeClass B f := by
  subst X'
  simp

private theorem kZeroIso_natural_on_objects (M : Specs.C04.ExactMaps hF) (X : E) :
    M.group 0 (kZeroIso A (Multiplicative.ofAdd (ExactKZero.ofObj A X))) =
      kZeroIso B (Multiplicative.ofAdd (ExactKZero.ofObj B (F.obj X))) := by
  let f := objectArrow A (obj A X)
  let g := treeArrow A (obj A X)
  apply (kZeroIso B).symm.injective
  rw [MulEquiv.symm_apply_apply, M.group_formula 0]
  have hp :
      Topology.piOneIso (zeroVertex B)
        (Topology.piSuccMap 0 M.bq (kZeroIso A (Multiplicative.ofAdd (ExactKZero.ofObj A X)))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((classifyingEdge (eqToHom M.q.point_eq.symm ≫ M.q.pointed.map f)).trans
            (classifyingEdge (eqToHom M.q.point_eq.symm ≫ M.q.pointed.map g)).symm)) := by
    rw [piOneIso_map, kZeroIso_ofObj]
    exact map_parallel_loop M.q.pointed M.q.point_eq f g M.bq.map M.bq_formula M.bq.point
  have hp' := congrArg ((Topology.piOneIso (zeroVertex B)).symm) hp
  rw [MulEquiv.symm_apply_apply] at hp'
  rw [hp', kZeroIso_inverse_parallel, edgeClass_transport M.q.point_eq,
    edgeClass_transport M.q.point_eq,
    edgeClass_pointed_difference M.q, show edgeClass A f = _ from edgeClass_object A X,
    show edgeClass A g = 0 from edgeClass_tree A _, sub_zero, ExactKZero.map_ofObj]

private theorem kZeroIso_natural (M : Specs.C04.ExactMaps hF) (x : Multiplicative (K₀ A)) :
    M.group 0 (kZeroIso A x) = kZeroIso B
      (Multiplicative.ofAdd (ExactKZero.map A B F hF x.toAdd)) := by
  let l := (kZeroIso B).symm.toMonoidHom.comp ((M.group 0).comp (kZeroIso A).toMonoidHom)
  let r := (ExactKZero.map A B F hF).toMultiplicative
  have h : l = r := by
    apply MonoidHom.toAdditive.injective
    apply ExactKZero.hom_ext A
    intro X
    have he := congrArg (kZeroIso B).symm (kZeroIso_natural_on_objects M X)
    rw [MulEquiv.symm_apply_apply] at he
    exact (congrArg Multiplicative.toAdd he).trans (ExactKZero.map_ofObj A B F hF X).symm
  apply (kZeroIso B).symm.injective
  rw [MulEquiv.symm_apply_apply]
  exact DFunLike.congr_fun h x

end Naturality

/-- Quillen's topological degree-zero group is the exact Grothendieck group,
with the comparison natural for the based maps of exact functors. -/
theorem comparison : Specs.C04.KZeroComparison.{u,v} := by
  refine ⟨fun A => kZeroIso A, ?_, ?_⟩
  · intro E _ _ _ A X
    exact ⟨Topology.classifyingEdge (objectArrow A (obj A X)),
      Topology.classifyingEdge (treeArrow A (obj A X)), fun _ => rfl, fun _ => rfl,
      kZeroIso_ofObj A X⟩
  · intro E D _ _ _ _ _ _ A B F hF M x
    exact kZeroIso_natural M x

end KTheoryFoundations.QuillenKZero

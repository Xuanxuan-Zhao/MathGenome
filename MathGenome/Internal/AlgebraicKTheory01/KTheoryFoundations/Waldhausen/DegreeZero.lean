import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.SConstruction
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EdgePresentation
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.DegreeZero
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! Waldhausen's computation of the connected components of the looped S-realization. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite P202.Cellular
open scoped Simplicial unitInterval

universe u v

namespace KTheoryFoundations.Waldhausen

open BisimplicialAxisSpec

abbrev ObjectGroup := @DegreeZeroSpec.ObjectGroup
abbrev objectRelators := @DegreeZeroSpec.objectRelators
abbrev objectClass := @DegreeZeroSpec.objectClass
abbrev flagEdge := @DegreeZeroSpec.flagEdge

private def loopComponents {X : Type u} [TopologicalSpace X] (x : X) :
    Topology.PiZero (Topology.Loops x) ≃ FundamentalGroup X x where
  toFun := ZerothHomotopy.lift
    (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) (by
      intro p q H
      apply congrArg FundamentalGroup.fromPath
      apply Quotient.sound
      refine ⟨⟨⟨⟨fun t => H t.1 t.2,
        Path.continuous_uncurry_iff.mpr H.continuous⟩, ?_, ?_⟩, ?_⟩⟩
      · intro t
        change H 0 t = p t
        rw [H.source]
      · intro t
        change H 1 t = q t
        rw [H.target]
      · rintro s t (rfl | rfl)
        · change H s 0 = p 0
          rw [(H s).source, p.source]
        · change H s 1 = p 1
          rw [(H s).target, p.target])
  invFun := fun p => Quotient.lift (s := Path.Homotopic.setoid x x) ZerothHomotopy.mk (fun a b ⟨H⟩ =>
    ZerothHomotopy.sound
      { toFun := H.eval
        continuous_toFun := Path.continuous_uncurry_iff.mp H.continuous
        source' := H.eval_zero
        target' := H.eval_one }) p.toPath
  left_inv p := by
    obtain ⟨p, rfl⟩ := ZerothHomotopy.mk_surjective p
    rfl
  right_inv q := by
    obtain ⟨p, hp⟩ := Quotient.exists_rep q.toPath
    have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = q :=
      congrArg FundamentalGroup.fromPath hp
    subst q
    rfl

variable {C : Type u} [Category.{v} C] (W : WaldhausenStructure C)

private abbrev B := doubleNerve W

private abbrev P := PresentedGroup (biRelators (B W) ∅)

private abbrev hClass (a : BiSimplex (B W) 1 0) : P W := PresentedGroup.of (.inl a)
private abbrev vClass (a : BiSimplex (B W) 0 1) : P W := PresentedGroup.of (.inr a)

private abbrev flagSimplex (A : S W 1) : BiSimplex (B W) 1 0 :=
  nerveEquiv.symm (⟨A⟩ : wS W 1)

private abbrev baseVertex : BiSimplex (B W) 0 0 :=
  nerveEquiv.symm (⟨zeroFlag W 0⟩ : wS W 0)

private lemma uniqueVertex (a : BiSimplex (B W) 0 0) : a = baseVertex W := by
  apply nerveEquiv.injective
  apply WideSubcategory.ext
  exact sZero_unique W _

private lemma emptyTree : (biEndpoints (B W)).IsSpanningTree ∅ := by
  have h : (biEndpoints (B W)).support ∅ = ⊥ := by
    ext a b
    simp [EdgeEndpoints.support]
  refine ⟨⟨by simp, by simp, h ▸ SimpleGraph.isAcyclic_bot⟩, ?_⟩
  have : Nonempty (BiSimplex (B W) 0 0) := ⟨baseVertex W⟩
  refine ⟨fun a b => ?_⟩
  rw [uniqueVertex W a, uniqueVertex W b]

private lemma restrict_horizontal {m n q : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (a : BiSimplex (B W) n q) :
    biPull (B W) f (𝟙 ⦋q⦌) a = ((restrictWeak W f).mapComposableArrows q).obj a := by
  let F := nerve (wS W m)
  let k : (nerve (wS W n)).obj (op ⦋q⦌) ⟶ F.obj (op ⦋q⦌) :=
    (nerveMap (restrictWeak W f)).app (op ⦋q⦌)
  have h : k ≫ F.map (𝟙 (op ⦋q⦌)) = k := by rw [F.map_id, Category.comp_id]
  exact congrArg (fun g => g a) h

private lemma restrict_vertical {p m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (a : BiSimplex (B W) p n) :
    biPull (B W) (𝟙 ⦋p⦌) f a = (nerve (wS W p)).map f.op a := by
  let F := simplicialWeakS W ⋙ nerveFunctor
  let k := (F.obj (op ⦋p⦌)).map f.op
  have h : (F.map (𝟙 (op ⦋p⦌))).app (op ⦋n⦌) ≫ k = k := by
    rw [F.map_id, NatTrans.id_app, Category.id_comp]
  exact congrArg (fun g => g a) h

private lemma hFace {p q : ℕ} (i : Fin (p + 2)) (a : BiSimplex (B W) (p + 1) q) :
    horizontalFace i a = ((restrictWeak W (SimplexCategory.δ i)).mapComposableArrows q).obj a :=
  restrict_horizontal W _ a

private lemma hDeg {p q : ℕ} (i : Fin (p + 1)) (a : BiSimplex (B W) p q) :
    horizontalDegeneracy i a =
      ((restrictWeak W (SimplexCategory.σ i)).mapComposableArrows q).obj a :=
  restrict_horizontal W _ a

private lemma vFace {p q : ℕ} (i : Fin (q + 2)) (a : BiSimplex (B W) p (q + 1)) :
    verticalFace i a = (nerve (wS W p)).δ i a :=
  restrict_vertical W _ a

private lemma vDeg {p q : ℕ} (i : Fin (q + 1)) (a : BiSimplex (B W) p q) :
    verticalDegeneracy i a = (nerve (wS W p)).σ i a :=
  restrict_vertical W _ a

private lemma hFace_obj {p : ℕ} (i : Fin (p + 2)) (a : BiSimplex (B W) (p + 1) 0) :
    nerveEquiv (horizontalFace i a) = (restrictWeak W (SimplexCategory.δ i)).obj (nerveEquiv a) := by
  rw [hFace]
  rfl

private lemma vFace_obj {p : ℕ} (i : Fin 2) (a : BiSimplex (B W) p 1) :
    nerveEquiv (verticalFace i a) = a.obj (i.succAbove 0) := by
  rw [vFace]
  exact nerve.δ_obj i a 0

private lemma vertical_constant (a : BiSimplex (B W) 0 1) :
    a = verticalDegeneracy 0 (baseVertex W) := by
  rw [vDeg]
  change a = (nerve (wS W 0)).σ 0 (nerveEquiv.symm ⟨zeroFlag W 0⟩)
  erw [nerve.σ_zero_nerveEquiv_symm]
  have h (i : Fin 2) : a.obj i = (⟨zeroFlag W 0⟩ : wS W 0) :=
    WideSubcategory.ext (sZero_unique W _)
  apply ComposableArrows.ext₁ (h 0) (h 1)
  apply WideSubcategory.hom_ext
  have hz : IsZero (a.obj 1).obj := by
    rw [h 1]
    exact zeroFlag_isZero W 0
  exact hz.eq_of_tgt _ _

private lemma zero_flag (a : BiSimplex (B W) 0 0) :
    W.zero = (evalOne W).obj (nerveEquiv (horizontalDegeneracy 0 a)).obj := by
  rw [uniqueVertex W a, hDeg]
  rfl

private lemma face_entry (a : BiSimplex (B W) 2 0) (i : Fin 3) :
    (evalOne W).obj (nerveEquiv (horizontalFace i a)).obj =
      (nerveEquiv a).obj.obj.obj
        (interval (i.succAbove 0) (i.succAbove 1) (Fin.succAboveOrderEmb i |>.monotone (by decide))) := by
  rw [hFace_obj]
  rfl

private lemma horizontal_degenerate (a : BiSimplex (B W) 0 0) :
    hClass W (horizontalDegeneracy 0 a) = 1 := by
  apply PresentedGroup.one_of_mem
  simp only [biRelators, Set.image_empty, Set.empty_union, Set.mem_union, Set.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))

private lemma vertical_trivial (a : BiSimplex (B W) 0 1) : vClass W a = 1 := by
  rw [vertical_constant W a]
  apply PresentedGroup.one_of_mem
  simp only [biRelators, Set.image_empty, Set.empty_union, Set.mem_union, Set.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨baseVertex W, rfl⟩)))

private lemma triangle (a : BiSimplex (B W) 2 0) :
    hClass W (horizontalFace 0 a) * hClass W (horizontalFace 2 a) =
      hClass W (horizontalFace 1 a) := by
  let h := fun a : BiSimplex (B W) 1 0 => FreeGroup.of (.inl a : BiEdge (B W))
  have hw : h (horizontalFace 0 a) * h (horizontalFace 2 a) * (h (horizontalFace 1 a))⁻¹ ∈
      biRelators (B W) ∅ := by
    simp only [biRelators, Set.image_empty, Set.empty_union, Set.mem_union, Set.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
  simpa only [map_mul, hClass, PresentedGroup.of, h] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem hw

private lemma square (a : BiSimplex (B W) 1 1) :
    hClass W (verticalFace 1 a) = hClass W (verticalFace 0 a) := by
  let h := fun a : BiSimplex (B W) 1 0 => FreeGroup.of (.inl a : BiEdge (B W))
  let v := fun a : BiSimplex (B W) 0 1 => FreeGroup.of (.inr a : BiEdge (B W))
  have hw : v (horizontalFace 0 a) * h (verticalFace 1 a) *
      (h (verticalFace 0 a) * v (horizontalFace 1 a))⁻¹ ∈ biRelators (B W) ∅ := by
    simp only [biRelators, Set.image_empty, Set.empty_union, Set.mem_union, Set.mem_range]
    exact Or.inr ⟨a, rfl⟩
  have he : vClass W (horizontalFace 0 a) * hClass W (verticalFace 1 a) =
      hClass W (verticalFace 0 a) * vClass W (horizontalFace 1 a) := by
    simpa only [map_mul, hClass, vClass, PresentedGroup.of, h, v] using
      PresentedGroup.mk_eq_mk_of_mul_inv_mem hw
  simpa only [vertical_trivial, one_mul, mul_one] using he

private lemma weak_flags {A D : S W 1} (f : (evalOne W).obj A ⟶ (evalOne W).obj D)
    (hf : W.weakEquivalences f) : hClass W (flagSimplex W A) = hClass W (flagSimplex W D) := by
  let F := evalOneFullyFaithful W
  let g : A ⟶ D := F.preimage f
  have hg : g.hom.app (row 1) = f := F.map_preimage f
  have hw : isWeak W g := by
    intro p
    obtain ⟨⟨i, j⟩, hij⟩ := p
    fin_cases i <;> fin_cases j
    · change W.weakEquivalences (g.hom.app (diagonal 0))
      have := (diagonalIsZero A 0).isIso (diagonalIsZero D 0) (g.hom.app (diagonal 0))
      exact W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
    · exact hg ▸ hf
    · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hij |>.elim
    · change W.weakEquivalences (g.hom.app (diagonal 1))
      have := (diagonalIsZero A 1).isIso (diagonalIsZero D 1) (g.hom.app (diagonal 1))
      exact W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
  let a : BiSimplex (B W) 1 1 :=
    (nerve.edgeMk (⟨g, hw⟩ : (⟨A⟩ : wS W 1) ⟶ ⟨D⟩)).edge
  have h₁ : verticalFace 1 a = flagSimplex W A :=
    nerveEquiv.injective ((vFace_obj W 1 a).trans rfl)
  have h₀ : verticalFace 0 a = flagSimplex W D :=
    nerveEquiv.injective ((vFace_obj W 0 a).trans rfl)
  rw [← h₁, ← h₀]
  exact square W a

private abbrev representative (A : C) := (sOneEquivalence W).inverse.obj A

private abbrev representativeIso (A : C) :
    (evalOne W).obj (representative W A) ≅ A :=
  (sOneEquivalence W).counitIso.app A

private def generator (A : C) : P W := hClass W (flagSimplex W (representative W A))

private lemma generator_eval (A : S W 1) :
    generator W ((evalOne W).obj A) = hClass W (flagSimplex W A) :=
  weak_flags W (representativeIso W _).hom
    (W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _))

private lemma generator_weak {A D : C} (f : A ⟶ D) (hf : W.weakEquivalences f) :
    generator W A = generator W D :=
  weak_flags W ((representativeIso W A).hom ≫ f ≫ (representativeIso W D).inv)
    (W.weakEquivalences.comp_mem _
      _ (W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _))
      (W.weakEquivalences.comp_mem _ _ hf
        (W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _))))

private lemma generator_iso {A D : C} (e : A ≅ D) : generator W A = generator W D :=
  generator_weak W e.hom
    (W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _))

private lemma generator_zero : generator W W.zero = 1 := by
  rw [zero_flag W (baseVertex W), generator_eval]
  exact (congrArg (hClass W) (nerveEquiv.symm_apply_apply _)).trans
    (horizontal_degenerate W (baseVertex W))

private lemma generator_triangle (a : BiSimplex (B W) 2 0) :
    generator W ((nerveEquiv a).obj.obj.obj (interval 1 2 (by decide))) *
      generator W ((nerveEquiv a).obj.obj.obj (row 1)) =
      generator W ((nerveEquiv a).obj.obj.obj (row 2)) := by
  have h := triangle W a
  have hface (i : Fin 3) : generator W ((evalOne W).obj (nerveEquiv (horizontalFace i a)).obj) =
      hClass W (horizontalFace i a) :=
    (generator_eval W _).trans (congrArg (hClass W)
      (nerveEquiv.symm_apply_apply (horizontalFace i a)))
  rw [← hface 0, ← hface 2, ← hface 1, face_entry W a 0, face_entry W a 2, face_entry W a 1] at h
  exact h

private lemma generator_cofibration {A D Q : C} {i : A ⟶ D} {q : D ⟶ Q}
    (h : IsCofibrationSequence W i q) : generator W Q * generator W A = generator W D := by
  obtain ⟨F, e₁, e₂, e₃, -⟩ := cofibrationSequence_realized i q h
  rw [generator_iso W e₁, generator_iso W e₂, ← generator_iso W e₃]
  exact generator_triangle W (nerveEquiv.symm (⟨F⟩ : wS W 2))

/-- The two inclusions into a pushout over zero give the split flags. -/
private lemma split_cofibration {A D S : C} {i : A ⟶ S} {j : D ⟶ S}
    (h : IsPushout (W.zeroIsZero.to_ D) (W.zeroIsZero.to_ A) j i) :
    ∃ q : S ⟶ D, IsCofibrationSequence W i q := by
  let z := W.zeroIsZero.from_ A ≫ W.zeroIsZero.to_ D
  have hw : W.zeroIsZero.to_ D ≫ 𝟙 D = W.zeroIsZero.to_ A ≫ z :=
    W.zeroIsZero.eq_of_src _ _
  let q := h.desc (𝟙 D) z hw
  have hj : j ≫ q = 𝟙 D := h.inl_desc _ _ _
  have hi : i ≫ q = z := h.inr_desc _ _ _
  have houter : IsPushout (W.zeroIsZero.to_ D)
      (W.zeroIsZero.to_ A ≫ W.zeroIsZero.from_ A) (j ≫ q) (W.zeroIsZero.to_ D) := by
    rw [hj, W.zeroIsZero.eq_of_src (W.zeroIsZero.to_ A ≫ W.zeroIsZero.from_ A) (𝟙 W.zero)]
    exact IsPushout.of_id_snd
  exact ⟨q, W.cofibration_of_isPushout h (W.cofibration_from_zero _ _),
    IsPushout.of_top houter hi h⟩

private lemma generators_commute (A D : C) : Commute (generator W A) (generator W D) := by
  have := W.hasPushout (W.zeroIsZero.to_ A) (W.zeroIsZero.to_ D)
    (W.cofibration_from_zero _ _)
  have h := IsPushout.of_hasPushout (W.zeroIsZero.to_ A) (W.zeroIsZero.to_ D)
  obtain ⟨qA, hA⟩ := split_cofibration W h
  obtain ⟨qD, hD⟩ := split_cofibration W h.flip
  exact (generator_cofibration W hA).trans (generator_cofibration W hD).symm

private lemma hClass_eq_generator (a : BiSimplex (B W) 1 0) :
    hClass W a = generator W ((evalOne W).obj (nerveEquiv a).obj) :=
  ((generator_eval W _).trans (congrArg (hClass W) (nerveEquiv.symm_apply_apply a))).symm

@[instance_reducible]
private def presentationCommGroup : CommGroup (P W) :=
  { (inferInstance : Group (P W)) with
    mul_comm := by
      have hpair : (Set.range (PresentedGroup.of : BiEdge (B W) → P W)).Pairwise Commute := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
        cases a with
        | inr a =>
          change Commute (vClass W a) _
          rw [vertical_trivial]
          exact Commute.one_left _
        | inl a =>
          cases b with
          | inr b =>
            change Commute _ (vClass W b)
            rw [vertical_trivial]
            exact Commute.one_right _
          | inl b =>
            change Commute (hClass W a) (hClass W b)
            rw [hClass_eq_generator, hClass_eq_generator]
            exact generators_commute W _ _
      have hc := Subgroup.isMulCommutative_closure hpair
      rw [PresentedGroup.closure_range_of] at hc
      intro a b
      have htop : IsMulCommutative (⊤ : Subgroup (P W)) := hc
      exact congrArg Subtype.val (mul_comm' (⟨a, trivial⟩ : (⊤ : Subgroup (P W))) ⟨b, trivial⟩) }

private lemma object_relator_zero {x : FreeAbelianGroup C} (h : x ∈ objectRelators W) :
    QuotientAddGroup.mk' (AddSubgroup.closure (objectRelators W)) x = 0 :=
  (QuotientAddGroup.eq_zero_iff x).mpr (AddSubgroup.subset_closure h)

private lemma object_zero : objectClass W W.zero = 0 :=
  object_relator_zero W (Or.inl (Or.inl rfl))

private lemma object_weak {A D : C} {f : A ⟶ D} (h : W.weakEquivalences f) :
    objectClass W A = objectClass W D := by
  have hz := object_relator_zero W
    (Or.inl (Or.inr ⟨A, D, f, h, rfl⟩) :
      FreeAbelianGroup.of D - FreeAbelianGroup.of A ∈ objectRelators W)
  exact (sub_eq_zero.mp (by simpa only [map_sub, objectClass, DegreeZeroSpec.objectClass] using hz)).symm

private lemma object_iso {A D : C} (e : A ≅ D) : objectClass W A = objectClass W D :=
  object_weak W (W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property e.hom))

private lemma object_cofibration {A D Q : C} {i : A ⟶ D} {q : D ⟶ Q}
    (h : IsCofibrationSequence W i q) :
    objectClass W D = objectClass W A + objectClass W Q := by
  have hz := object_relator_zero W
    (Or.inr ⟨A, D, Q, i, q, h, rfl⟩ :
      FreeAbelianGroup.of D - (FreeAbelianGroup.of A + FreeAbelianGroup.of Q) ∈ objectRelators W)
  exact sub_eq_zero.mp (by simpa only [map_sub, map_add, objectClass, DegreeZeroSpec.objectClass] using hz)

private def fromObjects : Multiplicative (ObjectGroup W) →* P W := by
  letI := presentationCommGroup W
  let f := FreeAbelianGroup.lift (fun A => Additive.ofMul (generator W A))
  refine (QuotientAddGroup.lift _ f ((AddSubgroup.closure_le _).mpr ?_)).toMultiplicativeLeft
  intro x hx
  have hv : f x = 0 := by
    rcases hx with (h | ⟨A, D, g, hg, rfl⟩) | ⟨A, D, Q, i, q, h, rfl⟩
    · obtain rfl : x = FreeAbelianGroup.of W.zero := h
      simp only [f, FreeAbelianGroup.lift_apply_of, generator_zero, ofMul_one]
    · simp only [f, map_sub, FreeAbelianGroup.lift_apply_of, generator_weak W g hg, sub_self]
    · simp only [f, map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_eq_zero,
        ← ofMul_mul]
      apply congrArg Additive.ofMul
      exact (generator_cofibration W h).symm.trans (mul_comm _ _)
  exact hv

private lemma fromObjects_apply (A : C) :
    fromObjects W (Multiplicative.ofAdd (objectClass W A)) = generator W A := by
  let : CommGroup (P W) := presentationCommGroup W
  exact congrArg Additive.toMul (FreeAbelianGroup.lift_apply_of
    (fun A => Additive.ofMul (generator W A)) A)

private def edgeValue : BiEdge (B W) → Multiplicative (ObjectGroup W) :=
  Sum.elim (fun a => Multiplicative.ofAdd (objectClass W ((evalOne W).obj (nerveEquiv a).obj)))
    (fun _ => 1)

private def toObjects : P W →* Multiplicative (ObjectGroup W) := by
  apply PresentedGroup.toGroup (f := edgeValue W)
  intro r hr
  simp only [biRelators, Set.image_empty, Set.empty_union, Set.mem_union, Set.mem_range] at hr
  rcases hr with ((((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · simp only [FreeGroup.lift_apply_of, edgeValue, Sum.elim_inl, ← zero_flag W a, object_zero]
    rfl
  · exact FreeGroup.lift_apply_of
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, edgeValue, Sum.elim_inl]
    apply congrArg Multiplicative.ofAdd
    rw [face_entry W a 0, face_entry W a 2, face_entry W a 1, add_comm]
    exact (object_cofibration W (sTwo_cofibrationSequence (nerveEquiv a).obj)).symm
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, edgeValue, Sum.elim_inr, one_mul, inv_one]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, edgeValue, Sum.elim_inl, Sum.elim_inr,
      one_mul, mul_one, mul_inv_eq_one]
    exact congrArg Multiplicative.ofAdd (object_weak W (a.hom.property (row 1)))

private lemma toObjects_apply (a : BiEdge (B W)) :
    toObjects W (PresentedGroup.of a) = edgeValue W a :=
  PresentedGroup.toGroup.of _

private def objectPresentation : Multiplicative (ObjectGroup W) ≃* P W := by
  have h₁ : (fromObjects W).comp (toObjects W) = MonoidHom.id (P W) := by
    apply PresentedGroup.ext
    intro a
    rw [MonoidHom.comp_apply, toObjects_apply]
    cases a with
    | inl a => exact (fromObjects_apply W _).trans (hClass_eq_generator W a).symm
    | inr a => exact (map_one (fromObjects W)).trans (vertical_trivial W a).symm
  have h₂ : (toObjects W).comp (fromObjects W) = MonoidHom.id _ := by
    apply MonoidHom.toAdditiveRight.injective
    let q := QuotientAddGroup.mk' (AddSubgroup.closure (objectRelators W))
    have hk : ((toObjects W).comp (fromObjects W)).toAdditiveRight.comp q =
        (MonoidHom.id (Multiplicative (ObjectGroup W))).toAdditiveRight.comp q := by
      apply FreeAbelianGroup.lift_ext
      intro A
      change (toObjects W) (fromObjects W (Multiplicative.ofAdd (objectClass W A))) =
        Multiplicative.ofAdd (objectClass W A)
      rw [fromObjects_apply, generator, hClass, toObjects_apply]
      exact congrArg Multiplicative.ofAdd (object_iso W (representativeIso W A))
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact DFunLike.congr_fun hk y
  exact
    { toFun := fromObjects W
      invFun := toObjects W
      left_inv := fun x => DFunLike.congr_fun h₂ x
      right_inv := fun x => DFunLike.congr_fun h₁ x
      map_mul' := (fromObjects W).map_mul }

private lemma remove_constant_detours {X : Type u} [TopologicalSpace X] {x y z : X}
    (a : Path x y) (b : Path x z) (p : Path y z) (hy : x = y) (hz : x = z)
    (ha : ∀ t, a t = x) (hb : ∀ t, b t = x) :
    Path.Homotopic.Quotient.mk ((a.trans p).trans b.symm) =
      Path.Homotopic.Quotient.mk (p.cast hy hz) := by
  subst y
  subst z
  have ha' : a = Path.refl x := Path.ext (funext ha)
  have hb' : b = Path.refl x := Path.ext (funext hb)
  rw [ha', hb']
  simp only [Path.refl_symm, Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- The object presentation gives precisely the components of the actual Waldhausen
K-space, with the operation induced by concatenation of based loops. -/
theorem degreeZeroPresentation : DegreeZeroSpec.degreeZeroPresentation.{u, v} := by
  intro C _ W
  obtain ⟨p, e, hp, he⟩ :=
    Topology.bisimplicialEdgePresentation (B W) (baseVertex W) ∅ (emptyTree W)
  let V : BiSimplex (B W) 0 0 → realizedS W :=
    fun a => Topology.vertex (X := Topology.bisimplicialDiagonal.obj (B W)) a
  have hp' (a : BiSimplex (B W) 0 0) (t : unitInterval) : p a t = realizedBasepoint W := by
    rcases hp a t with ⟨b, hb⟩ | h
    · exact hb.symm.trans (congrArg V (uniqueVertex W b))
    · obtain ⟨f, _⟩ := Set.mem_iUnion.mp h
      exact f.property.elim
  let comparison := (objectPresentation W).trans e
  let c := loopComponents (realizedBasepoint W)
  let inverse : Topology.PiZero (KSpace W) ≃ ObjectGroup W :=
    c.trans comparison.symm.toEquiv
  let group : AddCommGroup (Topology.PiZero (KSpace W)) := inverse.addCommGroup
  refine ⟨group, inverse.addEquiv.symm, ?_, ?_⟩
  · intro p q
    apply inverse.injective
    change inverse (ZerothHomotopy.mk (p.trans q)) =
      inverse (inverse.symm (inverse (ZerothHomotopy.mk q) + inverse (ZerothHomotopy.mk p)))
    rw [inverse.apply_symm_apply]
    exact comparison.symm.map_mul (c (ZerothHomotopy.mk q)) (c (ZerothHomotopy.mk p))
  intro A
  let a : BiEdge (B W) := .inl (flagSimplex W A)
  obtain ⟨q, hq, heq⟩ := he a
  have hs : realizedBasepoint W = V ((biEndpoints (B W)).source a) :=
    congrArg V (uniqueVertex W _).symm
  have ht : realizedBasepoint W = V ((biEndpoints (B W)).target a) :=
    congrArg V (uniqueVertex W _).symm
  refine ⟨q.cast hs ht, hq, ?_⟩
  apply c.injective
  change c (c.symm (comparison (Multiplicative.ofAdd (objectClass W ((evalOne W).obj A))))) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.cast hs ht))
  refine (c.apply_symm_apply _).trans ?_
  change e (fromObjects W (Multiplicative.ofAdd (objectClass W ((evalOne W).obj A)))) = _
  rw [fromObjects_apply, generator_eval]
  exact heq.trans (congrArg FundamentalGroup.fromPath
    (remove_constant_detours _ _ q hs ht (hp' _) (hp' _)))

end KTheoryFoundations.Waldhausen

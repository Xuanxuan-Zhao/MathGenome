import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.RelativeFlagFibers
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ProductPathFibers
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.FlagAdditivity
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.IsomorphismArrows
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.VerticalExactSequence
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology ZeroObject

universe u

namespace KTheoryFoundations.RelativeFlagFibers

open KTheoryFoundations.Specs.RelativeFlagFibers
open KTheoryFoundations.TopologyModelSpec
open KTheoryFoundations.Waldhausen (WaldhausenStructure sWaldhausen)
open KTheoryFoundations.Waldhausen.SConstructionSpec

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact
local notation "RelativeCofibration" =>
  _root_.Specs.KTheoryFoundations.Waldhausen.isRelativeCofibration
open KTheoryFoundations.Waldhausen.RelativeCofibrationSpec (cofibrations)

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

private theorem map_relative {W : WaldhausenStructure C} {V : WaldhausenStructure D}
    {F : C ⥤ D} (hF : Exact W V F)
    {A B A' B' : C} {i : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {j : A' ⟶ B'}
    (sq : CommSq i a b j) (hi : W.cofibrations i)
    (h : RelativeCofibration W sq) :
    RelativeCofibration V (sq.map F) := by
  obtain ⟨P, l, r, hp, hd⟩ := h
  let hp' := hF.2.2.2 hi hp
  refine ⟨F.obj P, F.map l, F.map r, hp', ?_⟩
  have e : hp'.desc (F.map b) (F.map j) (sq.map F).w =
      F.map (hp.desc b j sq.w) := by
    apply hp'.hom_ext
    · rw [hp'.inl_desc, ← F.map_comp, hp.inl_desc]
    · rw [hp'.inr_desc, ← F.map_comp, hp.inr_desc]
  rw [e]
  exact hF.2.1 _ hd

private theorem mapS_exact {W : WaldhausenStructure C} {V : WaldhausenStructure D}
    {F : C ⥤ D} (hF : Exact W V F) (zF : F.obj W.zero = V.zero) (n : ℕ) :
    Exact (sWaldhausen W n) (sWaldhausen V n) (mapSStrict W V F hF zF n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change IsZero ((mapSStrict W V F hF zF n).obj (zeroFlag W n))
    rw [strictMap_zeroFlag]
    exact Waldhausen.zeroFlag_isZero V n
  · intro A B f hf
    change cofibrations W n f at hf
    change cofibrations V n _
    exact ⟨fun j => hF.2.1 _ (hf.1 j), fun i j h =>
      map_relative hF _ (A.property.2.1 0 i j (Fin.zero_le i) h.le) (hf.2 i j h)⟩
  · intro A B f hf p
    exact hF.2.2.1 _ (hf p)
  · intro A B X P i f j k hi hp
    have hi' := (Waldhausen.relativeOnSubquotients W n hi).1
    have hp' := Waldhausen.sPushout_isPointwise W n hi hp
    apply IsPushout.of_map_of_faithful (ObjectProperty.ι (IsSObject V))
    exact IsPushout.of_forall_isPushout_app (fun p => hF.2.2.2 (hi' p) (hp' p))

/-- The standard relative cofibrations give the functorial vertical construction. -/
def verticalConstruction : VerticalConstruction.{u} where
  stage X n := sWaldhausen X.structureData n
  relative _ _ := ⟨rfl, rfl, rfl⟩
  restrictExact X {_ _} α := Waldhausen.restrictS_exact X.structureData α _ _
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  mapExact f n := mapS_exact f.property.1 f.property.2 n

private theorem nerve_zeroVertex (L : VerticalConstruction.{u}) (k : ℕ)
    {X Y : WaldhausenCat.{u}} (f : X ⟶ Y) :
    ((L.nerve k).map f).app (op ⦋0⦌) (L.zeroVertex k X) = L.zeroVertex k Y := by
  induction k generalizing X Y with
  | zero =>
    change (nerveMap ((weakCategory.map f).toFunctor)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ _) = ComposableArrows.mk₀ _
    exact (nerveMap_app_mk₀ (weakCategory.map f).toFunctor _).trans
      (congrArg (fun Z => ComposableArrows.mk₀ (⟨Z⟩ :
        WideSubcategory Y.structureData.weakEquivalences)) f.property.2)
  | succ k ih =>
    exact ih ((L.simplicial.map f).app (op ⦋0⦌))

theorem map_basepoint (L : VerticalConstruction.{u}) (k : ℕ)
    {X Y : WaldhausenCat.{u}} (f : X ⟶ Y) :
    (L.space k).map f (L.basepoint k X) = L.basepoint k Y :=
  (Topology.vertexNaturality ((L.nerve k).map f) (L.zeroVertex k X)).trans
    (congrArg vertex (nerve_zeroVertex L k f))

private theorem zero_simplices_unique (L : VerticalConstruction.{u}) (k : ℕ)
    (X : WaldhausenCat.{u}) (h : ∀ x : X.carrier, x = X.structureData.zero) :
    ∀ x : (L.nerve k).obj X _⦋0⦌, x = L.zeroVertex k X := by
  induction k generalizing X with
  | zero =>
    intro x
    change ComposableArrows (WideSubcategory X.structureData.weakEquivalences) 0 at x
    obtain ⟨D, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact congrArg (fun z => ComposableArrows.mk₀ (⟨z⟩ :
      WideSubcategory X.structureData.weakEquivalences)) (h D.obj)
  | succ k ih =>
    intro x
    exact ih ((L.simplicial.obj X).obj (op ⦋0⦌))
      (fun A => (Waldhausen.sZero_unique X.structureData A).trans (L.relative X 0).1.symm) x

private theorem positive_zero_simplices_unique (L : VerticalConstruction.{u}) (k : ℕ)
    (X : WaldhausenCat.{u}) (x : (L.nerve (k + 1)).obj X _⦋0⦌) :
    x = L.zeroVertex (k + 1) X :=
  zero_simplices_unique L k ((L.simplicial.obj X).obj (op ⦋0⦌))
    (fun A => (Waldhausen.sZero_unique X.structureData A).trans (L.relative X 0).1.symm) x

private theorem pathConnected_realization {S : SSet.{u}} (v : S _⦋0⦌)
    (hv : ∀ x : S _⦋0⦌, x = v) : PathConnectedSpace (realization.obj S) := by
  let b := vertex v
  have h : ∀ x : realization.obj S, Joined x b := by
    intro x
    obtain ⟨n, a, t, rfl⟩ := Topology.exists_simplexMap_eq S x
    let α : ⦋0⦌ ⟶ n := SimplexCategory.Hom.mk (OrderHom.const _ (0 : Fin (n.len + 1)))
    let s := SimplexCategory.toTop.map α default
    have hs : simplexMap a s = b := by
      have e := DFunLike.congr_fun (congrArg TopCat.Hom.hom (Topology.simplexOperators α a)) default
      change simplexMap a s = simplexMap (S.map α.op a) default at e
      exact e.trans (congrArg vertex (hv (S.map α.op a)))
    rw [← hs]
    exact (PathConnectedSpace.joined t s).map (simplexMap a).hom.continuous
  exact ⟨⟨b⟩, fun x y => (h x).trans (h y).symm⟩

/-- A positive (S)-construction has one diagonal vertex, so its realization is path connected. -/
theorem verticalPathConnected (L : VerticalConstruction.{u}) (k : ℕ)
    (X : WaldhausenCat.{u}) : PathConnectedSpace ((L.space (k + 1)).obj X) :=
  pathConnected_realization (L.zeroVertex (k + 1) X) (positive_zero_simplices_unique L k X)

section ExactModels

open KTheoryFoundations.Specs.RelativeFlags (Relative Quotient PointwiseConflation
  ExtensionClosed IsRelativeDiagram IsQuotientDiagram stageObject stageMap)
open KTheoryFoundations.RelativeFlags (relativeBiproducts quotientBiproducts relativeExact
  quotientExact exactWaldhausen waldhausen_exact_of_exact)

open private zero_exactDiagram pointwise_iff from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]

private def chooseZero (W : WaldhausenStructure C) (z : C) (hz : IsZero z) :
    WaldhausenStructure C where
  zero := z
  zeroIsZero := hz
  cofibration_from_zero X f := by
    let e := hz.iso W.zeroIsZero
    have h₁ := W.isomorphisms_le_cofibrations e.hom
      (MorphismProperty.isomorphisms.infer_property _)
    have h₂ := W.cofibration_from_zero X (e.inv ≫ f)
    simpa only [Iso.hom_inv_id_assoc] using W.cofibrations.comp_mem _ _ h₁ h₂
  __ := W

private theorem exact_chooseZero {W : WaldhausenStructure C} {T : WaldhausenStructure D}
    {F : C ⥤ D} (hF : Exact W T F) (z : C) (hz : IsZero z) (q : D) (hq : IsZero q) :
    Exact (chooseZero W z hz) (chooseZero T q hq) F :=
  ⟨hF.1.of_iso (F.mapIso (hz.iso W.zeroIsZero)), hF.2⟩

variable (A : ExactStructureData V) (U : ObjectProperty V)
  (hU : ExtensionClosed A U) (h0 : U (0 : V))

private def relativeZero (n : ℕ) (h0 : U (0 : V)) : Relative A U n :=
  ⟨(Functor.const (Ar (n + 1))).obj 0, zero_exactDiagram A _, fun _ _ => h0⟩

private def quotientZero (n : ℕ) (h0 : U (0 : V)) : Quotient A U n :=
  ⟨(Functor.const (Ar n)).obj 0, zero_exactDiagram A _, fun _ => h0⟩

private def relativeModel (n : ℕ) : WaldhausenStructure (Relative A U n) :=
  letI := relativeBiproducts A U n hU h0
  chooseZero (exactWaldhausen (relativeExact A U n hU h0)) (relativeZero A U n h0)
    (IsZero.of_full_of_faithful_of_isZero (show ObjectProperty (Ar (n + 1) ⥤ V) from IsRelativeDiagram A U).ι _
      (Functor.isZero _ (fun _ => isZero_zero V)))

private def quotientModel (n : ℕ) : WaldhausenStructure (Quotient A U n) :=
  letI := quotientBiproducts A U n hU h0
  chooseZero (exactWaldhausen (quotientExact A U n hU h0)) (quotientZero A U n h0)
    (IsZero.of_full_of_faithful_of_isZero (show ObjectProperty (Ar n ⥤ V) from IsQuotientDiagram A U).ι _
      (Functor.isZero _ (fun _ => isZero_zero V)))

private theorem relative_model (n : ℕ) : DiagramModel A (relativeModel A U hU h0 n) := by
  refine ⟨rfl, ?_, rfl⟩
  ext X Y f
  refine ⟨?_, ?_⟩ <;> rintro ⟨Z, p, w, h⟩
  · exact ⟨Z, p, w, (pointwise_iff A (IsRelativeDiagram A U) _).mp h⟩
  · exact ⟨Z, p, w, (pointwise_iff A (IsRelativeDiagram A U) _).mpr h⟩

private theorem quotient_model (n : ℕ) : DiagramModel A (quotientModel A U hU h0 n) := by
  refine ⟨rfl, ?_, rfl⟩
  ext X Y f
  refine ⟨?_, ?_⟩ <;> rintro ⟨Z, p, w, h⟩
  · exact ⟨Z, p, w, (pointwise_iff A (IsQuotientDiagram A U) _).mp h⟩
  · exact ⟨Z, p, w, (pointwise_iff A (IsQuotientDiagram A U) _).mpr h⟩

private theorem constant_zero (n : ℕ) :
    (RelativeFlags.constant A U n h0).obj 0 = relativeZero A U n h0 := by
  apply ObjectProperty.FullSubcategory.ext
  have e (p : Ar (n + 1)) : stageObject (0 : V)
      (KTheoryFoundations.Specs.RelativeFlags.constantActive p) = 0 := by
    generalize KTheoryFoundations.Specs.RelativeFlags.constantActive p = b
    cases b <;> rfl
  refine CategoryTheory.Functor.ext e fun p q f => ?_
  exact ((isZero_zero V).of_iso (eqToIso (e q))).eq_of_tgt _ _

private theorem constant_quotient (n : ℕ) :
    RelativeFlags.constant A U n h0 ⋙ RelativeFlags.quotient A U n =
      (Functor.const V).obj (quotientZero A U n h0) := by
  have h (X : V) :
      ((RelativeFlags.constant A U n h0 ⋙ RelativeFlags.quotient A U n).obj X) =
        quotientZero A U n h0 := by
    apply ObjectProperty.FullSubcategory.ext
    have e (p : Ar n) :
        KTheoryFoundations.Specs.RelativeFlags.constantActive
          (KTheoryFoundations.Specs.RelativeFlags.positiveIntervals n p) = false := by
      simp only [KTheoryFoundations.Specs.RelativeFlags.constantActive]
      change decide (p.val.1.succ = 0 ∧ _) = false
      simp [Fin.succ_ne_zero]
    have ho (p : Ar n) : stageObject X (KTheoryFoundations.Specs.RelativeFlags.constantActive
        (KTheoryFoundations.Specs.RelativeFlags.positiveIntervals n p)) = 0 := by
      rw [e p]
      rfl
    refine CategoryTheory.Functor.ext ho fun p q f => ?_
    exact (isZero_zero V).eq_of_tgt _ _
  refine CategoryTheory.Functor.ext h fun X Y f => ?_
  have hz : IsZero (quotientZero A U n h0) :=
    IsZero.of_full_of_faithful_of_isZero
      (show ObjectProperty (Ar n ⥤ V) from IsQuotientDiagram A U).ι _
      (Functor.isZero _ (fun _ => isZero_zero V))
  exact (hz.of_iso (eqToIso (h Y))).eq_of_tgt _ _

/-- The strict zero diagrams orient the actual pointwise exact flag models. -/
def relativeModels : RelativeModels A U where
  ambient := exactWaldhausen A
  source := relativeModel A U hU h0
  target := quotientModel A U hU h0
  ambient_model := ⟨rfl, rfl, rfl⟩
  source_model := relative_model A U hU h0
  target_model := quotient_model A U hU h0
  eval_strict n := by
    let := relativeBiproducts A U n hU h0
    exact ⟨exact_chooseZero (waldhausen_exact_of_exact
      (RelativeFlags.evaluate_exact A U n hU h0)) _ _ _ _, rfl⟩
  quotient_strict n := by
    let := relativeBiproducts A U n hU h0
    let := quotientBiproducts A U n hU h0
    exact ⟨exact_chooseZero (waldhausen_exact_of_exact
      (RelativeFlags.quotient_exact A U n hU h0)) _ _ _ _, rfl⟩
  initialZero_strict n := by
    let := relativeBiproducts A U n hU h0
    let := quotientBiproducts A U n hU h0
    exact ⟨exact_chooseZero (waldhausen_exact_of_exact
      (RelativeFlags.initial_zero_exact A U n hU h0)) _ _ _ _, rfl⟩
  source_restrict {m n} α := by
    let := relativeBiproducts A U m.len hU h0
    let := relativeBiproducts A U n.len hU h0
    exact ⟨exact_chooseZero (waldhausen_exact_of_exact
      (RelativeFlags.relative_restriction_exact A U α (relativeExact A U n.len hU h0)
        (relativeExact A U m.len hU h0) (pointwise_iff A _) (pointwise_iff A _))) _ _ _ _, rfl⟩
  target_restrict {m n} α := by
    let := quotientBiproducts A U m.len hU h0
    let := quotientBiproducts A U n.len hU h0
    exact ⟨exact_chooseZero (waldhausen_exact_of_exact
      (RelativeFlags.quotient_restriction_exact A U α (quotientExact A U n.len hU h0)
        (quotientExact A U m.len hU h0) (pointwise_iff A _) (pointwise_iff A _))) _ _ _ _, rfl⟩
  constantFlag n := by
    letI := relativeBiproducts A U n hU h0
    exact ⟨RelativeFlags.constant A U n h0, exact_chooseZero (waldhausen_exact_of_exact
      (RelativeFlags.constant_exact A U n hU h0)) _ _ _ _, constant_zero A U h0 n⟩
  constant_diagram _ := rfl
  constant_restrict α := RelativeFlags.restrict_constant A U α h0
  constant_quotient := constant_quotient A U h0

open private zero_pushout_iff latching_inflation from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

private def underlyingExact {X Y : WaldhausenCat.{u}} (f : X ⟶ Y) :
    _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor X.structureData Y.structureData :=
  ⟨f.val, f.property.1⟩

/-- The natural conflation of relative flags satisfies the latching condition
needed by Waldhausen functor additivity. -/
theorem flagExactSequence (n : SimplexCategoryᵒᵖ) :
    let M := relativeModels A U hU h0
    let B := M.relative.obj n
    _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence
      B.structureData B.structureData
      (F' := underlyingExact (M.evaluation n ≫ M.constants.app n))
      (F := underlyingExact (𝟙 B))
      (F'' := underlyingExact (M.projection.app n ≫ M.sectionFlag n))
      (RelativeFlags.includeConstant A U n.unop.len h0) (RelativeFlags.project A U n.unop.len) := by
  let j := n.unop.len
  let := relativeBiproducts A U j hU h0
  let R := relativeExact A U j hU h0
  let W := relativeModel A U hU h0 j
  let ι := RelativeFlags.includeConstant A U j h0
  let π := RelativeFlags.project A U j
  have conf (X : Relative A U j) :
      ∃ w : ι.app X ≫ π.app X = 0, R.IsConflation (ShortComplex.mk _ _ w) :=
    RelativeFlags.constant_sequence A U j hU h0 X
  refine ⟨?_, ?_⟩
  · intro X
    obtain ⟨w, h⟩ := conf X
    exact ⟨R.admissibleMono_f h, (zero_pushout_iff W.zeroIsZero w).mpr (R.isCokernel h)⟩
  · intro X Y f hf
    obtain ⟨wX, hX⟩ := conf X
    obtain ⟨wY, hY⟩ := conf Y
    let a : (ShortComplex.mk _ _ wX) ⟶ (ShortComplex.mk _ _ wY) :=
      ShortComplex.homMk ((RelativeFlags.evaluate A U j ⋙ RelativeFlags.constant A U j h0).map f)
        f ((RelativeFlags.quotient A U j ⋙ RelativeFlags.initialZero A U j).map f)
        (ι.naturality f) (π.naturality f)
    have hq : R.AdmissibleMono a.τ₃ :=
      ((relativeModels A U hU h0).projection.app n ≫
        (relativeModels A U hU h0).sectionFlag n).property.1.2.1 _ hf
    obtain ⟨P, l, r, hp, hr⟩ := latching_inflation R hX hY a hq
    exact ⟨P, l, r, hp, hr⟩

end ExactModels

section ConstantMaps

private def oneWaldhausen : WaldhausenStructure (Discrete (PUnit.{u + 1})) where
  zero := ⟨PUnit.unit⟩
  zeroIsZero :=
    { unique_to := fun X => ⟨⟨⟨Discrete.eqToHom (Subsingleton.elim _ _)⟩, fun _ => Subsingleton.elim _ _⟩⟩
      unique_from := fun X => ⟨⟨⟨Discrete.eqToHom (Subsingleton.elim _ _)⟩, fun _ => Subsingleton.elim _ _⟩⟩ }
  cofibrations := ⊤
  weakEquivalences := ⊤
  cofibrations_comp := inferInstance
  weakEquivalences_comp := inferInstance
  isomorphisms_le_cofibrations := le_top
  isomorphisms_le_weakEquivalences := le_top
  cofibration_from_zero _ _ := trivial
  hasPushout {A B X} i f _ := by
    have : IsIso f := by cases f with | mk e => cases e; infer_instance
    exact (IsPushout.of_vert_isIso
      (show CommSq i f (𝟙 B) (inv f ≫ i) from ⟨by simp⟩)).hasPushout
  cofibration_of_isPushout _ _ := trivial
  gluing _ _ _ _ _ _ _ _ _ _ _ _ := trivial

private def toOne (X : WaldhausenCat.{u}) : X ⟶ WaldhausenCat.of oneWaldhausen :=
  ⟨(Functor.const _).obj oneWaldhausen.zero,
    ⟨oneWaldhausen.zeroIsZero, fun {_ _} _ _ => by change True; trivial,
      fun {_ _} _ _ => by change True; trivial,
      fun {_ _ _ _ _ _ _ _} _ _ => IsPushout.of_id_fst⟩, rfl⟩

private def fromOne (X : WaldhausenCat.{u}) : WaldhausenCat.of oneWaldhausen ⟶ X :=
  ⟨(Functor.const _).obj X.structureData.zero,
    ⟨X.structureData.zeroIsZero, fun {_ _} _ _ => X.structureData.cofibrations.id_mem _,
      fun {_ _} _ _ => X.structureData.weakEquivalences.id_mem _,
      fun {_ _ _ _ _ _ _ _} _ _ => IsPushout.of_id_fst⟩, rfl⟩

private theorem iterated_simplices_unique (L : VerticalConstruction.{u}) (k : ℕ)
    (X : WaldhausenCat.{u}) (h : ∀ x : X.carrier, x = X.structureData.zero)
    (n : SimplexCategoryᵒᵖ) : Subsingleton (((L.nerve k).obj X).obj n) := by
  induction k generalizing X with
  | zero =>
    change Subsingleton (ComposableArrows (WideSubcategory X.structureData.weakEquivalences)
      n.unop.len)
    refine ⟨fun a b => CategoryTheory.Functor.ext (fun p => ?_) (fun p q f => ?_)⟩
    · exact congrArg (fun x => (⟨x⟩ : WideSubcategory X.structureData.weakEquivalences))
        ((h (a.obj p).obj).trans (h (b.obj p).obj).symm)
    · apply WideSubcategory.hom_ext
      exact (X.structureData.zeroIsZero.of_iso (eqToIso (h (a.obj p).obj))).eq_of_src _ _
  | succ k ih =>
    let Y := (L.simplicial.obj X).obj n
    change Subsingleton (((L.nerve k).obj Y).obj n)
    apply ih Y
    intro B
    change B = (L.stage X n.unop.len).zero
    rw [(L.relative X n.unop.len).1]
    apply ObjectProperty.FullSubcategory.ext
    exact CategoryTheory.Functor.ext (fun p => h (B.obj.obj p)) (fun p _ _ =>
      (X.structureData.zeroIsZero.of_iso (eqToIso (h (B.obj.obj p)))).eq_of_src _ _)

private theorem realization_subsingleton (S : SSet.{u}) (v : S _⦋0⦌)
    (h : ∀ n, Subsingleton (S.obj n)) : Subsingleton (realization.obj S) := by
  have H (x : realization.obj S) : x = vertex v := by
    obtain ⟨n, a, t, rfl⟩ := Topology.exists_simplexMap_eq S x
    let α : n ⟶ ⦋0⦌ := SimplexCategory.Hom.mk (OrderHom.const _ (0 : Fin 1))
    have e : a = S.map α.op v := (h _).elim _ _
    rw [e]
    have eq := DFunLike.congr_fun (congrArg TopCat.Hom.hom (Topology.simplexOperators α v)) t
    exact eq.symm.trans (congrArg (simplexMap v) (Subsingleton.elim _ _))
  exact ⟨fun a b => (H a).trans (H b).symm⟩

private theorem const_space_map (L : VerticalConstruction.{u}) (k : ℕ)
    {X Y : WaldhausenCat.{u}} (f : X ⟶ Y)
    (hf : f.val = (Functor.const X.carrier).obj Y.structureData.zero)
    (x : (L.space k).obj X) :
    (L.space k).map f x = L.basepoint k Y := by
  have e : f = toOne X ≫ fromOne Y := Subtype.ext hf
  let One := WaldhausenCat.of oneWaldhausen.{u}
  have h : Subsingleton ((L.space k).obj One) :=
    realization_subsingleton _ (L.zeroVertex k One)
      (iterated_simplices_unique L k One (fun a => by rcases a with ⟨⟨⟩⟩; rfl))
  rw [e, Functor.map_comp]
  change (L.space k).map (fromOne Y) ((L.space k).map (toOne X) x) = _
  rw [h.elim ((L.space k).map (toOne X) x) (L.basepoint k One)]
  exact map_basepoint L k (fromOne Y)

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
  {A : ExactStructureData V} {U : ObjectProperty V} (M : RelativeModels A U)

/-- A constant flag determines a point of the path fiber by the constant path. -/
def constantFiberMap (L : VerticalConstruction.{u}) (k : ℕ) (n : SimplexCategoryᵒᵖ) :
    C((L.space k).obj (WaldhausenCat.of M.ambient),
      HomotopyFiber ((L.space k).map (M.projection.app n)).hom
        (L.basepoint k (M.quotients.obj n))) := by
  let T := L.space k
  let c := T.map (M.constants.app n)
  let q := T.map (M.projection.app n)
  let z := L.basepoint k (M.quotients.obj n)
  have e (x : T.obj (WaldhausenCat.of M.ambient)) : q (c x) = z := by
    have h := const_space_map L k (M.constants.app n ≫ M.projection.app n)
      (M.constant_quotient n.unop.len) x
    rw [Functor.map_comp] at h
    exact h
  exact ⟨fun x => ⟨(c x, ContinuousMap.const _ z), (e x).symm, rfl⟩,
    (c.hom.continuous.prodMk continuous_const).subtype_mk _⟩

/-- The comparison on the zero fibers commutes with the constant-flag maps. -/
theorem constantFiberMap_naturality (L : VerticalConstruction.{u}) (k : ℕ)
    {m n : SimplexCategoryᵒᵖ} (α : m ⟶ n) :
    let T := L.space k
    ∃ h : (T.map (M.quotients.map α)).hom.comp (T.map (M.projection.app m)).hom =
        (T.map (M.projection.app n)).hom.comp (T.map (M.relative.map α)).hom,
      (T.map (M.quotients.map α) (L.basepoint k (M.quotients.obj m)) =
        L.basepoint k (M.quotients.obj n)) ∧
      ∀ x, HEq (fiberMap (T.map (M.relative.map α)).hom (T.map (M.quotients.map α)).hom
        h (L.basepoint k (M.quotients.obj m)) (constantFiberMap M L k m x))
        (constantFiberMap M L k n x) := by
  let T := L.space k
  have hq := congrArg TopCat.Hom.hom ((Functor.map_comp T _ _).symm.trans
    ((congrArg T.map (M.projection.naturality α).symm).trans (Functor.map_comp T _ _)))
  refine ⟨hq, map_basepoint L k (M.quotients.map α), ?_⟩
  intro x
  have hc := congrArg (fun f => T.map f x) (M.constants.naturality α)
  change T.map (𝟙 _ ≫ M.constants.app n) x = T.map (M.constants.app m ≫ M.relative.map α) x at hc
  rw [Category.id_comp, Functor.map_comp] at hc
  have e : (T.map (M.relative.map α)) (T.map (M.constants.app m) x) =
      (T.map (M.constants.app n)) x := hc.symm
  have z := map_basepoint L k (M.quotients.map α)
  unfold fiberMap constantFiberMap
  exact (Subtype.heq_iff_coe_eq (fun p => by rw [z])).2
    (Prod.ext e (ContinuousMap.ext fun _ => z))

end ConstantMaps

section Additivity

open scoped unitInterval
open KTheoryFoundations.Waldhausen.FlagAdditivitySpec
open KTheoryFoundations.Waldhausen.RelativeCofibrationSpec
  (IsRelativeStructure RealizesSequence pointwiseFamily source middle quotient)
open KTheoryFoundations.Specs.RelativeFlags (ExtensionClosed)

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]

/-- The one-direction looped additivity homotopy for the actual natural
conflation of flags. -/
theorem looped_relativeFlag_sequence (hAdd : ExactFunctorAdditivity.{u})
    (A : ExactStructureData V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : SimplexCategoryᵒᵖ) :
    let M := relativeModels A U hU h0
    let B := M.relative.obj n
    let W := B.structureData
    let f := underlyingExact (M.evaluation n ≫ M.constants.app n)
    let g := underlyingExact (M.projection.app n ≫ M.sectionFlag n)
    let m := underlyingExact (𝟙 B)
    let X := kification (TopCat.of (KSpace W))
    ∃ H : C(I × X, X),
      (∀ x : X, H (0, x) = (KMap W W m.val m.property).map x) ∧
      (∀ x : X, H (1, x) = loopSum W
        ((KMap W W f.val f.property).map x, (KMap W W g.val g.property).map x)) ∧
      (∀ t : I, H (t, KBasepoint W) = KBasepoint W) :=
  hAdd (F₁ := underlyingExact ((relativeModels A U hU h0).evaluation n ≫
      (relativeModels A U hU h0).constants.app n))
    (F₂ := underlyingExact (𝟙 ((relativeModels A U hU h0).relative.obj n)))
    (F₃ := underlyingExact ((relativeModels A U hU h0).projection.app n ≫
      (relativeModels A U hU h0).sectionFlag n))
    _ _ _ _ (flagExactSequence A U hU h0 n)

/-- The natural conflation factors through the actual category of extensions
by an exact functor with the indicated source, middle term, and quotient. -/
theorem flagExtensionFunctor (A : ExactStructureData V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : SimplexCategoryᵒᵖ) :
    let M := relativeModels A U hU h0
    let B := M.relative.obj n
    let W := B.structureData
    ∃ H : B.carrier ⥤ S W 2,
      RealizesSequence W (RelativeFlags.includeConstant A U n.unop.len h0)
        (RelativeFlags.project A U n.unop.len) H ∧
      Exact W (sWaldhausen W 2) H := by
  let M := relativeModels A U hU h0
  let B := M.relative.obj n
  let W := B.structureData
  exact (Waldhausen.exactSequence_iff W W (sWaldhausen W 2) ⟨rfl, rfl, rfl⟩
    (F₁ := underlyingExact (M.evaluation n ≫ M.constants.app n))
    (F₂ := underlyingExact (𝟙 B))
    (F₃ := underlyingExact (M.projection.app n ≫ M.sectionFlag n)) _ _).mp
      (flagExactSequence A U hU h0 n)

/-- The unlooped two-step comparison replaces an exact map to extensions
by the split extension of its actual pair of end terms, on realization. -/
theorem realizedSplitExtensionHomotopy (hQ : QuotientFunctorExact.{u})
    (hAdd : RealizedFlagAdditivity.{u}) (W : WaldhausenStructure C)
    (V : WaldhausenStructure D) (G : D ⥤ S W 2)
    (hG : Exact V (sWaldhausen W 2) G) :
    let T := sWaldhausen W 2
    let P := Waldhausen.familyWaldhausen W (Fin 2)
    let r := realizedMapStrict V T (G ⋙ normalizeZeros T)
      (exactComposite hG (normalize_isExact T)) (ite_eq_left hG.1)
    ∃ (q : BasedMap (realizedBasepoint T) (realizedBasepoint P))
      (s : BasedMap (realizedBasepoint P) (realizedBasepoint T)),
      q = realizedMapStrict T P (successiveQuotients W 2)
        (hQ W 2 T P ⟨rfl, rfl, rfl⟩ ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩) rfl ∧
      ((s.map.comp q.map).comp r.map).Homotopic r.map := by
  let T := sWaldhausen W 2
  let P := Waldhausen.familyWaldhausen W (Fin 2)
  have hT : IsRelativeStructure W 2 T := ⟨rfl, rfl, rfl⟩
  have hP : pointwiseFamily W 2 P := ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  let F := Waldhausen.splitFlag W 2
  have hF := Waldhausen.splitFlag_isExact P T hP hT
  let r := realizedMapStrict V T (G ⋙ normalizeZeros T)
    (exactComposite hG (normalize_isExact T)) (ite_eq_left hG.1)
  let q := realizedMapStrict T P (successiveQuotients W 2)
    (hQ W 2 T P hT hP) (successiveQuotients_zero W 2 T P hT hP)
  let s := realizedMapStrict P T (F ⋙ normalizeZeros T)
    (exactComposite hF (normalize_isExact T)) (ite_eq_left hF.1)
  have hh := hAdd W 2 T P hT hP (hQ W 2 T P hT hP) F hF (Waldhausen.splitFlag_data W 2)
  refine ⟨q, s, rfl, ?_⟩
  obtain ⟨H⟩ := hh.2.1
  exact ⟨H.toHomotopy.compContinuousMap r.map⟩

end Additivity

section StandardQuotient

open KTheoryFoundations.Specs.RelativeFlags (Relative Quotient ExtensionClosed IsQuotientDiagram
  liftQuotient)
open KTheoryFoundations.RelativeFlags (quotientBiproducts quotientExact exactWaldhausen
  subcategoryBiproducts subcategoryExact toStandardS fromStandardS)
open private pointwise_iff from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]

/-- The comparison of the quotient diagrams with the chosen-zero standard
(S_j U) is strictly zero preserving for the pointwise models. -/
def standardQuotientMap (A : ExactStructureData V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : SimplexCategoryᵒᵖ) :
    letI := subcategoryBiproducts A U hU h0
    (relativeModels A U hU h0).quotients.obj n ⟶
      (verticalConstruction.simplicial.obj
        (WaldhausenCat.of (exactWaldhausen (subcategoryExact A U hU h0)))).obj n := by
  letI := subcategoryBiproducts A U hU h0
  letI := quotientBiproducts A U n.unop.len hU h0
  let W := exactWaldhausen (subcategoryExact A U hU h0)
  let Q := quotientExact A U n.unop.len hU h0
  let T := sWaldhausen W n.unop.len
  let F := toStandardS A U hU h0 n.unop.len
  have hF : Exact (exactWaldhausen Q) T F :=
    RelativeFlags.toStandardS_exact A U hU h0 n.unop.len Q (pointwise_iff A _) T ⟨rfl, rfl, rfl⟩
  refine ⟨F, ⟨hF.1.of_iso (F.mapIso
    ((quotientModel A U hU h0 n.unop.len).zeroIsZero.iso (isZero_zero _))), hF.2⟩, ?_⟩
  change F.obj (quotientZero A U n.unop.len h0) = zeroFlag W n.unop.len
  apply ObjectProperty.FullSubcategory.ext
  let Z : U.FullSubcategory := ⟨0, h0⟩
  have hz : IsZero Z :=
    IsZero.of_full_of_faithful_of_isZero U.ι _ (isZero_zero V)
  have e : normalizedObj W Z = W.zero := ite_eq_left hz
  refine CategoryTheory.Functor.ext (fun _ => e) (fun p q f => ?_)
  exact (W.zeroIsZero.of_iso (eqToIso e)).eq_of_tgt _ _

theorem standardQuotientMap_isEquivalence (A : ExactStructureData V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : SimplexCategoryᵒᵖ) :
    (standardQuotientMap A U hU h0 n).val.IsEquivalence :=
  RelativeFlags.toStandardS_isEquivalence A U hU h0 n.unop.len

end StandardQuotient

section Retractions

open KTheoryFoundations.Specs.RelativeFlags (ExtensionClosed)

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
  (A : ExactStructureData V) (U : ObjectProperty V) (hU : ExtensionClosed A U)
  (h0 : U (0 : V))

private theorem constant_eval (n : SimplexCategoryᵒᵖ) :
    let M := relativeModels A U hU h0
    M.constants.app n ≫ M.evaluation n = 𝟙 _ :=
  Subtype.ext (by rfl)

theorem section_projection (M : RelativeModels A U) (n : SimplexCategoryᵒᵖ) :
    M.sectionFlag n ≫ M.projection.app n = 𝟙 _ :=
  Subtype.ext (RelativeFlags.quotient_section A U n.unop.len)

/-- Evaluating the initial term retracts the constant-flag map to the zero fiber. -/
theorem constantFiberMap_retracted (L : VerticalConstruction.{u}) (k : ℕ)
    (n : SimplexCategoryᵒᵖ) :
    let M := relativeModels A U hU h0
    let T := L.space k
    ((T.map (M.evaluation n)).hom.comp
      (fiberProjection (T.map (M.projection.app n)).hom
        (L.basepoint k (M.quotients.obj n)))).comp (constantFiberMap M L k n) =
      ContinuousMap.id _ := by
  let M := relativeModels A U hU h0
  let T := L.space k
  ext x
  have h := congrArg (fun f => T.map f x) (constant_eval A U hU h0 n)
  rw [Functor.map_comp] at h
  exact h.trans (DFunLike.congr_fun (congrArg TopCat.Hom.hom (T.map_id _)) x)

end Retractions

/-- Naturally isomorphic strict exact functors induce homotopic unlooped maps. -/
theorem realizedMapStrict_homotopic {W : WaldhausenStructure C} {V : WaldhausenStructure D}
    {F G : C ⥤ D} (hF : Exact W V F) (hG : Exact W V G)
    (zF : F.obj W.zero = V.zero) (zG : G.obj W.zero = V.zero) (e : F ≅ G) :
    (realizedMapStrict W V F hF zF).map.Homotopic (realizedMapStrict W V G hG zG).map :=
  (Waldhausen.realizedMapStrict_homotopic_of_iso hF hG zF zG e).homotopic


section UnloopedRelativeAdditivity

open KTheoryFoundations.Waldhausen.FlagAdditivitySpec
open KTheoryFoundations.Waldhausen.RelativeCofibrationSpec
  (IsRelativeStructure RealizesSequence pointwiseFamily source middle quotient)
open KTheoryFoundations.Specs.RelativeFlags (ExtensionClosed)
open private normalizationNaturalIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

private theorem realizedMapStrict_comp {E : Type u} [Category.{u} E]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {T : WaldhausenStructure E}
    {F : C ⥤ D} {G : D ⥤ E}
    (hF : Exact W V F) (hG : Exact V T G)
    (zF : F.obj W.zero = V.zero) (zG : G.obj V.zero = T.zero) :
    (realizedMapStrict W T (F ⋙ G) (exactComposite hF hG) ((congrArg G.obj zF).trans zG)).map =
      (realizedMapStrict V T G hG zG).map.comp (realizedMapStrict W V F hF zF).map := by
  change (bisimplicialRealization.map
    (exactDoubleNerve W T (F ⋙ G) (exactComposite hF hG) _)).hom = _
  let f := exactDoubleNerve W V F hF zF
  let g := exactDoubleNerve V T G hG zG
  change (bisimplicialRealization.map (f ≫ g)).hom = _
  exact congrArg TopCat.Hom.hom (bisimplicialRealization.map_comp f g)

private theorem realizedMapStrict_id (W : WaldhausenStructure C) :
    (realizedMapStrict W W (𝟭 _) (Waldhausen.exactIdentity W) rfl).map =
      ContinuousMap.id _ := by
  change (bisimplicialRealization.map (𝟙 (doubleNerve W))).hom = _
  exact congrArg TopCat.Hom.hom (bisimplicialRealization.map_id (doubleNerve W))

/-- The map taking a pair to the middle term of its split extension. -/
def realizedSplitSum (W : WaldhausenStructure C) :
    C(realizedS (Waldhausen.familyWaldhausen W (Fin 2)), realizedS W) := by
  let T := sWaldhausen W 2
  let P := Waldhausen.familyWaldhausen W (Fin 2)
  let F := Waldhausen.splitFlag W 2
  have hT : IsRelativeStructure W 2 T := ⟨rfl, rfl, rfl⟩
  have hP : pointwiseFamily W 2 P := ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  have hF := Waldhausen.splitFlag_isExact P T hP hT
  have hM := Waldhausen.evalS_exact W 2 T hT (row (2 : Fin 3))
  let s := realizedMapStrict P T (F ⋙ normalizeZeros T)
    (exactComposite hF (normalize_isExact T)) (ite_eq_left hF.1)
  exact (realizedMapStrict T W (middle W) hM rfl).map.comp s.map

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]

/-- For an exact natural cofibration sequence with identity middle term,
the split sum of the end terms realizes to a map homotopic to the identity. -/
private theorem realized_sequence_splitSum (hQ : QuotientFunctorExact.{u})
    (hAdd : RealizedFlagAdditivity.{u}) {B : WaldhausenCat.{u}} (f g : B ⟶ B)
    (i : f.val ⟶ (𝟙 B : B ⟶ B).val) (p : (𝟙 B : B ⟶ B).val ⟶ g.val)
    (h : _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence
      B.structureData B.structureData (F' := underlyingExact f)
      (F := underlyingExact (𝟙 B)) (F'' := underlyingExact g) i p) :
    let W := B.structureData
    let P := Waldhausen.familyWaldhausen W (Fin 2)
    ∃ (ends : B.carrier ⥤ (Fin 2 → B.carrier)) (he : Exact W P ends)
      (ze : ends.obj W.zero = P.zero),
      Nonempty (f.val ≅ ends ⋙ familyProjection _ 0) ∧
      Nonempty (g.val ≅ ends ⋙ familyProjection _ 1) ∧
      ((realizedSplitSum W).comp (realizedMapStrict W P ends he ze).map).Homotopic
        (ContinuousMap.id _) := by
  let W := B.structureData
  let T := sWaldhausen W 2
  let P := Waldhausen.familyWaldhausen W (Fin 2)
  have hT : IsRelativeStructure W 2 T := ⟨rfl, rfl, rfl⟩
  have hP : pointwiseFamily W 2 P := ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  obtain ⟨G, ⟨e₁, e₂, e₃, _, _⟩, hG⟩ :=
    (Waldhausen.exactSequence_iff W W T hT (F₁ := underlyingExact f)
      (F₂ := underlyingExact (𝟙 B)) (F₃ := underlyingExact g) i p).mp h
  let H := G ⋙ normalizeZeros T
  have hH : Exact W T H := exactComposite hG (normalize_isExact T)
  have zH : H.obj W.zero = T.zero := ite_eq_left hG.1
  let η : G ≅ H := Functor.isoWhiskerLeft G (normalizationNaturalIso T)
  let Q := successiveQuotients W 2
  have hQ' := hQ W 2 T P hT hP
  have zQ : Q.obj T.zero = P.zero := successiveQuotients_zero W 2 T P hT hP
  let ends := H ⋙ Q
  have he : Exact W P ends := exactComposite hH hQ'
  have ze : ends.obj W.zero = P.zero := (congrArg Q.obj zH).trans zQ
  refine ⟨ends, he, ze, ⟨e₁.trans (Functor.isoWhiskerRight η (source W))⟩,
    ⟨e₃.trans (Functor.isoWhiskerRight η (quotient W))⟩, ?_⟩
  let F := Waldhausen.splitFlag W 2
  have hF := Waldhausen.splitFlag_isExact P T hP hT
  let q := realizedMapStrict T P Q hQ' zQ
  let s := realizedMapStrict P T (F ⋙ normalizeZeros T)
    (exactComposite hF (normalize_isExact T)) (ite_eq_left hF.1)
  let r := realizedMapStrict W T H hH zH
  have hM := Waldhausen.evalS_exact W 2 T hT (row (2 : Fin 3))
  let m := realizedMapStrict T W (middle W) hM rfl
  have hsplit : ((s.map.comp q.map).comp r.map).Homotopic r.map := by
    have hh := (hAdd W 2 T P hT hP hQ' F hF (Waldhausen.splitFlag_data W 2)).2.1
    obtain ⟨K⟩ := hh
    exact ⟨K.toHomotopy.compContinuousMap r.map⟩
  have heval : (m.map.comp r.map).Homotopic (ContinuousMap.id _) := by
    have e : H ⋙ middle W ≅ 𝟭 B.carrier :=
      (e₂.trans (Functor.isoWhiskerRight η (middle W))).symm
    rw [← realizedMapStrict_comp hH hM zH rfl, ← realizedMapStrict_id W]
    exact realizedMapStrict_homotopic (exactComposite hH hM) (Waldhausen.exactIdentity W)
      _ rfl e
  have hleft : (realizedMapStrict W P ends he ze).map = q.map.comp r.map :=
    realizedMapStrict_comp hH hQ' zH zQ
  rw [hleft]
  exact ((ContinuousMap.Homotopic.refl m.map).comp hsplit).trans heval

/-- The constant and initial-zero quotient flags give the two end terms of the
relative flag sequence on the one-direction realization. -/
theorem realized_relativeFlag_splitSum (hQ : QuotientFunctorExact.{u})
    (hAdd : RealizedFlagAdditivity.{u})
    (A : ExactStructureData V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : SimplexCategoryᵒᵖ) :
    let M := relativeModels A U hU h0
    let B := M.relative.obj n
    let W := B.structureData
    let P := Waldhausen.familyWaldhausen W (Fin 2)
    ∃ (ends : B.carrier ⥤ (Fin 2 → B.carrier)) (he : Exact W P ends)
      (ze : ends.obj W.zero = P.zero),
      Nonempty ((M.evaluation n ≫ M.constants.app n).val ≅ ends ⋙ familyProjection _ 0) ∧
      Nonempty ((M.projection.app n ≫ M.sectionFlag n).val ≅ ends ⋙ familyProjection _ 1) ∧
      ((realizedSplitSum W).comp (realizedMapStrict W P ends he ze).map).Homotopic
        (ContinuousMap.id _) :=
  realized_sequence_splitSum hQ hAdd _ _ _ _ (flagExactSequence A U hU h0 n)

end UnloopedRelativeAdditivity

section FiberTransport

open scoped unitInterval
open private continuous_fiberPath_eval pathFamilyToFiber
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ProductPathFibers

variable {X : Type u} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private def fiberPathHomotopy {f : C(X, Y)} {y : Y}
    {a b : ∀ p : HomotopyFiber f y, Path (f p.val.1) y}
    (ha : Continuous (fun p : HomotopyFiber f y × I => a p.1 p.2))
    (hb : Continuous (fun p : HomotopyFiber f y × I => b p.1 p.2))
    (H : ∀ p, (a p).Homotopy (b p))
    (hH : Continuous (fun p : (I × HomotopyFiber f y) × I => H p.1.2 (p.1.1, p.2))) :
    (pathFamilyToFiber (fiberProjection f y) a ha).Homotopy
      (pathFamilyToFiber (fiberProjection f y) b hb) where
  toContinuousMap := pathFamilyToFiber ((fiberProjection f y).comp ContinuousMap.snd)
    (fun p => (H p.2).eval p.1) hH
  map_zero_left p := by
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Path.toContinuousMap ((H p).eval_zero))
  map_one_left p := by
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Path.toContinuousMap ((H p).eval_one))

/-- Transport of the path homotopy fiber by concatenation at its target endpoint. -/
def fiberTransport (f : C(X, Y)) {y z : Y} (γ : Path y z) :
    C(HomotopyFiber f y, HomotopyFiber f z) :=
  pathFamilyToFiber (fiberProjection f y) (fun p => (fiberPath p).trans γ)
    (Path.trans_continuous_family fiberPath (continuous_fiberPath_eval (f := f) (b := y))
      (fun _ => γ) (γ.continuous.comp continuous_snd))

private theorem continuous_path_reparam_symm {P : Type*} [TopologicalSpace P]
    {a b : P → Y} (p : ∀ x, Path (a x) (b x))
    (hp : Continuous (fun x : P × I => p x.1 x.2))
    (φ : I → I) (hφ : Continuous φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    Continuous (fun x : (I × P) × I =>
      (Path.Homotopy.reparam (p x.1.2) φ hφ h0 h1).symm (x.1.1, x.2)) := by
  let t : Path (0 : I) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  let K := (Path.Homotopy.reparam t φ hφ h0 h1).symm
  change Continuous (fun x : (I × P) × I => p x.1.2 (K (x.1.1, x.2)))
  exact hp.comp ((continuous_snd.comp continuous_fst).prodMk
    (K.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

private theorem transport_retract (f : C(X, Y)) {y z : Y} (γ : Path y z) :
    ((fiberTransport f γ.symm).comp (fiberTransport f γ)).Homotopic
      (ContinuousMap.id _) := by
  let P := HomotopyFiber f y
  let a (p : P) := ((fiberPath p).trans γ).trans γ.symm
  let b (p : P) := (fiberPath p).trans (γ.trans γ.symm)
  let c (p : P) := (fiberPath p).trans (Path.refl y)
  have continuous_constTrans {z : Y} (δ : Path y z) :
      Continuous (fun p : P × I => ((fiberPath p.1).trans δ) p.2) :=
    Path.trans_continuous_family fiberPath (continuous_fiberPath_eval (f := f) (b := y))
      (fun _ => δ) (δ.continuous.comp continuous_snd)
  have ha : Continuous (fun p : P × I => a p.1 p.2) :=
    Path.trans_continuous_family (fun p => (fiberPath p).trans γ)
      (continuous_constTrans γ) (fun _ => γ.symm) (γ.symm.continuous.comp continuous_snd)
  have hb : Continuous (fun p : P × I => b p.1 p.2) := continuous_constTrans (γ.trans γ.symm)
  have hc : Continuous (fun p : P × I => c p.1 p.2) := continuous_constTrans (Path.refl y)
  have hab : Continuous (fun p : (I × P) × I =>
      (Path.Homotopy.transAssoc (fiberPath p.1.2) γ γ.symm) (p.1.1, p.2)) := by
    exact continuous_path_reparam_symm b hb
      (fun t => ⟨Path.Homotopy.transAssocReparamAux t,
        Path.Homotopy.transAssocReparamAux_mem_I t⟩)
      (Path.Homotopy.continuous_transAssocReparamAux.subtype_mk _)
      (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
      (Subtype.ext Path.Homotopy.transAssocReparamAux_one)
  let J := (Path.Homotopy.reflTransSymm γ).symm
  have hbc : Continuous (fun p : (I × P) × I =>
      ((Path.Homotopy.refl (fiberPath p.1.2)).hcomp J) (p.1.1, p.2)) := by
    change Continuous (fun p : (I × P) × I => ((fiberPath p.1.2).trans (J.eval p.1.1)) p.2)
    exact Path.trans_continuous_family (fun p : I × P => fiberPath p.2)
      ((continuous_fiberPath_eval (f := f) (b := y)).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      (fun p : I × P => J.eval p.1)
      (J.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hc' : Continuous (fun p : (I × P) × I =>
      (Path.Homotopy.transRefl (fiberPath p.1.2)) (p.1.1, p.2)) := by
    exact continuous_path_reparam_symm fiberPath (continuous_fiberPath_eval (f := f) (b := y))
      (fun t => ⟨Path.Homotopy.transReflReparamAux t,
        Path.Homotopy.transReflReparamAux_mem_I t⟩)
      (Path.Homotopy.continuous_transReflReparamAux.subtype_mk _)
      (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
      (Subtype.ext Path.Homotopy.transReflReparamAux_one)
  let H₁ := fiberPathHomotopy ha hb (fun p => Path.Homotopy.transAssoc (fiberPath p) γ γ.symm) hab
  let H₂ := fiberPathHomotopy hb hc (fun p => (Path.Homotopy.refl (fiberPath p)).hcomp J) hbc
  let H₃ := fiberPathHomotopy hc (continuous_fiberPath_eval (f := f) (b := y))
    (fun p => Path.Homotopy.transRefl (fiberPath p)) hc'
  exact ⟨(H₁.trans H₂).trans H₃⟩

/-- Transport along the reversed path is a homotopy inverse. -/
theorem fiberTransport_homotopyInverse (f : C(X, Y)) {y z : Y} (γ : Path y z) :
    P202Specs.Topology.HasHomotopyInverse (fiberTransport f γ) := by
  refine ⟨fiberTransport f γ.symm, transport_retract f γ, ?_⟩
  simpa only [Path.symm_symm] using transport_retract f γ.symm

end FiberTransport

section ProductWaldhausen

open CategoryTheory.Prod

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

private theorem prod_pushout {A B X P : C × D} {i : A ⟶ B} {f : A ⟶ X}
    {j : B ⟶ P} {k : X ⟶ P} (h₁ : IsPushout i.1 f.1 j.1 k.1)
    (h₂ : IsPushout i.2 f.2 j.2 k.2) : IsPushout i f j k := by
  refine IsPushout.mk' (hom_ext h₁.w h₂.w) ?_ ?_
  · intro T g g' hj hk
    exact hom_ext
      (h₁.hom_ext (congrArg (fun g => g.1) hj) (congrArg (fun g => g.1) hk))
      (h₂.hom_ext (congrArg (fun g => g.2) hj) (congrArg (fun g => g.2) hk))
  · intro T a b h
    have h₁' := congrArg (fun g => g.1) h
    have h₂' := congrArg (fun g => g.2) h
    exact ⟨⟨h₁.desc a.1 b.1 h₁', h₂.desc a.2 b.2 h₂'⟩,
      hom_ext (h₁.inl_desc ..) (h₂.inl_desc ..), hom_ext (h₁.inr_desc ..) (h₂.inr_desc ..)⟩

private theorem prod_pushout_fst {A B X P : C × D} {i : A ⟶ B} {f : A ⟶ X}
    {j : B ⟶ P} {k : X ⟶ P} (h : IsPushout i f j k) : IsPushout i.1 f.1 j.1 k.1 := by
  refine IsPushout.mk' (congrArg (fun g => g.1) h.w) ?_ ?_
  · intro T g g' hj hk
    have eq : (⟨g, 𝟙 P.2⟩ : P ⟶ (T, P.2)) = ⟨g', 𝟙 P.2⟩ :=
      h.hom_ext (hom_ext hj rfl) (hom_ext hk rfl)
    exact congrArg (fun g => g.1) eq
  · intro T a b e
    let a' : B ⟶ (T, P.2) := ⟨a, j.2⟩
    let b' : X ⟶ (T, P.2) := ⟨b, k.2⟩
    let w : i ≫ a' = f ≫ b' := hom_ext e (congrArg (fun g => g.2) h.w)
    exact ⟨(h.desc a' b' w).1, congrArg (fun g => g.1) (h.inl_desc a' b' w),
      congrArg (fun g => g.1) (h.inr_desc a' b' w)⟩

private theorem prod_pushout_snd {A B X P : C × D} {i : A ⟶ B} {f : A ⟶ X}
    {j : B ⟶ P} {k : X ⟶ P} (h : IsPushout i f j k) : IsPushout i.2 f.2 j.2 k.2 := by
  refine IsPushout.mk' (congrArg (fun g => g.2) h.w) ?_ ?_
  · intro T g g' hj hk
    have eq : (⟨𝟙 P.1, g⟩ : P ⟶ (P.1, T)) = ⟨𝟙 P.1, g'⟩ :=
      h.hom_ext (hom_ext rfl hj) (hom_ext rfl hk)
    exact congrArg (fun g => g.2) eq
  · intro T a b e
    let a' : B ⟶ (P.1, T) := ⟨j.1, a⟩
    let b' : X ⟶ (P.1, T) := ⟨k.1, b⟩
    let w : i ≫ a' = f ≫ b' := hom_ext (congrArg (fun g => g.1) h.w) e
    exact ⟨(h.desc a' b' w).2, congrArg (fun g => g.2) (h.inl_desc a' b' w),
      congrArg (fun g => g.2) (h.inr_desc a' b' w)⟩

/-- The product Waldhausen category, with coordinatewise cofibrations and
weak equivalences. -/
def productWaldhausen (W : WaldhausenStructure C) (V : WaldhausenStructure D) :
    WaldhausenStructure (C × D) where
  zero := (W.zero, V.zero)
  zeroIsZero :=
    { unique_to := fun X => ⟨⟨⟨⟨W.zeroIsZero.to_ X.1, V.zeroIsZero.to_ X.2⟩⟩, fun f =>
        hom_ext (W.zeroIsZero.eq_of_src _ _) (V.zeroIsZero.eq_of_src _ _)⟩⟩
      unique_from := fun X => ⟨⟨⟨⟨W.zeroIsZero.from_ X.1, V.zeroIsZero.from_ X.2⟩⟩, fun f =>
        hom_ext (W.zeroIsZero.eq_of_tgt _ _) (V.zeroIsZero.eq_of_tgt _ _)⟩⟩ }
  cofibrations := fun _ _ f => W.cofibrations f.1 ∧ V.cofibrations f.2
  weakEquivalences := fun _ _ f => W.weakEquivalences f.1 ∧ V.weakEquivalences f.2
  cofibrations_comp := ⟨fun f g hf hg =>
    ⟨W.cofibrations.comp_mem f.1 g.1 hf.1 hg.1, V.cofibrations.comp_mem f.2 g.2 hf.2 hg.2⟩⟩
  weakEquivalences_comp := ⟨fun f g hf hg =>
    ⟨W.weakEquivalences.comp_mem f.1 g.1 hf.1 hg.1, V.weakEquivalences.comp_mem f.2 g.2 hf.2 hg.2⟩⟩
  isomorphisms_le_cofibrations X Y f hf := by
    have ⟨h₁, h₂⟩ := (isIso_prod_iff (P := X.1) (Q := Y.1) (S := X.2) (T := Y.2)).mp hf
    exact ⟨W.isomorphisms_le_cofibrations _ h₁, V.isomorphisms_le_cofibrations _ h₂⟩
  isomorphisms_le_weakEquivalences X Y f hf := by
    have ⟨h₁, h₂⟩ := (isIso_prod_iff (P := X.1) (Q := Y.1) (S := X.2) (T := Y.2)).mp hf
    exact ⟨W.isomorphisms_le_weakEquivalences _ h₁, V.isomorphisms_le_weakEquivalences _ h₂⟩
  cofibration_from_zero X f := ⟨W.cofibration_from_zero X.1 f.1, V.cofibration_from_zero X.2 f.2⟩
  hasPushout {A B X} i f hi := by
    let := W.hasPushout i.1 f.1 hi.1
    let := V.hasPushout i.2 f.2 hi.2
    exact (prod_pushout (P := (pushout i.1 f.1, pushout i.2 f.2))
      (j := (pushout.inl i.1 f.1, pushout.inl i.2 f.2))
      (k := (pushout.inr i.1 f.1, pushout.inr i.2 f.2))
      (.of_hasPushout i.1 f.1) (.of_hasPushout i.2 f.2)).hasPushout
  cofibration_of_isPushout h hi :=
    ⟨W.cofibration_of_isPushout (prod_pushout_fst h) hi.1,
      V.cofibration_of_isPushout (prod_pushout_snd h) hi.2⟩
  gluing {_ _ _ _ _ _ _ _} {_ _ _ _ _ _ j' k'} h h' a b x hb hx hi hi' wa wb wx := by
    constructor
    · have h₁ := prod_pushout_fst h
      have h₁' := prod_pushout_fst h'
      have e := W.gluing h₁ h₁' a.1 b.1 x.1
        (congrArg (fun g => g.1) hb) (congrArg (fun g => g.1) hx) hi.1 hi'.1 wa.1 wb.1 wx.1
      convert e using 1
      apply h₁.hom_ext
      · rw [h₁.inl_desc]
        exact congrArg (fun g => g.1) (h.inl_desc (b ≫ j') (x ≫ k') _)
      · rw [h₁.inr_desc]
        exact congrArg (fun g => g.1) (h.inr_desc (b ≫ j') (x ≫ k') _)
    · have h₂ := prod_pushout_snd h
      have h₂' := prod_pushout_snd h'
      have e := V.gluing h₂ h₂' a.2 b.2 x.2
        (congrArg (fun g => g.2) hb) (congrArg (fun g => g.2) hx) hi.2 hi'.2 wa.2 wb.2 wx.2
      convert e using 1
      apply h₂.hom_ext
      · rw [h₂.inl_desc]
        exact congrArg (fun g => g.2) (h.inl_desc (b ≫ j') (x ≫ k') _)
      · rw [h₂.inr_desc]
        exact congrArg (fun g => g.2) (h.inr_desc (b ≫ j') (x ≫ k') _)

def productModel (X Y : WaldhausenCat.{u}) : WaldhausenCat.{u} :=
  WaldhausenCat.of (productWaldhausen X.structureData Y.structureData)

def productFst (X Y : WaldhausenCat.{u}) : productModel X Y ⟶ X :=
  ⟨CategoryTheory.Prod.fst _ _, ⟨X.structureData.zeroIsZero,
    fun {_ _} _ h => h.1, fun {_ _} _ h => h.1,
    fun {_ _ _ _ _ _ _ _} _ h => prod_pushout_fst h⟩, rfl⟩

def productSnd (X Y : WaldhausenCat.{u}) : productModel X Y ⟶ Y :=
  ⟨CategoryTheory.Prod.snd _ _, ⟨Y.structureData.zeroIsZero,
    fun {_ _} _ h => h.2, fun {_ _} _ h => h.2,
    fun {_ _ _ _ _ _ _ _} _ h => prod_pushout_snd h⟩, rfl⟩

def productPair {X Y Z : WaldhausenCat.{u}} (f : X ⟶ Y) (g : X ⟶ Z) :
    X ⟶ productModel Y Z :=
  ⟨f.val.prod' g.val, ⟨(by
      change IsZero (f.val.obj X.structureData.zero, g.val.obj X.structureData.zero)
      rw [f.property.2, g.property.2]
      exact (productWaldhausen Y.structureData Z.structureData).zeroIsZero),
    fun {_ _} i h => ⟨f.property.1.2.1 i h, g.property.1.2.1 i h⟩,
    fun {_ _} i h => ⟨f.property.1.2.2.1 i h, g.property.1.2.2.1 i h⟩,
    fun {_ _ _ _ _ _ _ _} hi h =>
      prod_pushout (f.property.1.2.2.2 hi h) (g.property.1.2.2.2 hi h)⟩,
    Prod.ext f.property.2 g.property.2⟩

end ProductWaldhausen

section FiberComparisons

open P202Specs.Topology (HasHomotopyInverse IsWeakHomotopyEquivalence PointedMap
  higherInduced componentMap)
open P202.Topology (weakHomotopyEquivalence_of_homotopic weakHomotopyEquivalence_comp
  weakHomotopyEquivalence_of_comp componentMap_comp higherInduced_comp)

variable {X Y X' Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']

open private weak_of_homotopy_inverse from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ProductPathFibers

private theorem weak_of_homotopyInverse {f : C(X, Y)} (h : HasHomotopyInverse f) :
    IsWeakEquivalence f := by
  obtain ⟨g, h₁, h₂⟩ := h
  exact weak_of_homotopy_inverse f g h₁ h₂

/-- Maps of commuting squares commute with path transport. -/
theorem fiberTransport_naturality {f : C(X, Y)} {g : C(X', Y')}
    (a : C(X, X')) (b : C(Y, Y')) (h : b.comp f = g.comp a)
    {y z : Y} (γ : Path y z) :
    (fiberMap a b h z).comp (fiberTransport f γ) =
      (fiberTransport g (γ.map b.continuous)).comp (fiberMap a b h y) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact congrArg Path.toContinuousMap ((fiberPath p).map_trans γ b.continuous)

/-- In a strictly commuting square over a path-connected source base,
one weak equivalence on path fibers suffices to check every fiber. -/
theorem all_fiberMaps_weak_of_one {f : C(X, Y)} {g : C(X', Y')}
    (a : C(X, X')) (b : C(Y, Y')) (h : b.comp f = g.comp a)
    (z : Y) (hc : PathConnectedSpace Y) (hz : IsWeakEquivalence (fiberMap a b h z)) :
    ∀ y, IsWeakEquivalence (fiberMap a b h y) := by
  let := hc
  intro y
  let γ := (PathConnectedSpace.joined y z).somePath
  have fγ := (Topology.whiteheadCompatibility _).1
    (weak_of_homotopyInverse (fiberTransport_homotopyInverse f γ))
  have gγ := (Topology.whiteheadCompatibility _).1
    (weak_of_homotopyInverse (fiberTransport_homotopyInverse g (γ.map b.continuous)))
  have e := weakHomotopyEquivalence_comp _ _ fγ ((Topology.whiteheadCompatibility _).1 hz)
  rw [fiberTransport_naturality a b h γ] at e
  exact (Topology.whiteheadCompatibility _).2 (weakHomotopyEquivalence_of_comp _ _ gγ e)

end FiberComparisons

section ProductStages

open CategoryTheory.Prod (hom_ext)

private theorem relative_prod {W : WaldhausenStructure C} {V : WaldhausenStructure D}
    {A B A' B' : C × D} {i : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {j : A' ⟶ B'}
    (sq : CommSq i a b j)
    (h₁ : RelativeCofibration W (sq.map (CategoryTheory.Prod.fst C D)))
    (h₂ : RelativeCofibration V (sq.map (CategoryTheory.Prod.snd C D))) :
    RelativeCofibration (productWaldhausen W V) sq := by
  obtain ⟨P, l, r, p, hp⟩ := h₁
  obtain ⟨Q, l', r', q, hq⟩ := h₂
  let H : IsPushout i a (⟨l, l'⟩ : B ⟶ (P, Q)) (⟨r, r'⟩ : A' ⟶ (P, Q)) :=
    prod_pushout p q
  refine ⟨(P, Q), ⟨l, l'⟩, ⟨r, r'⟩, H, ?_⟩
  have e : H.desc b j sq.w =
      ⟨p.desc b.1 j.1 (congrArg (fun f => f.1) sq.w),
       q.desc b.2 j.2 (congrArg (fun f => f.2) sq.w)⟩ := by
    apply H.hom_ext
    · rw [H.inl_desc]
      exact hom_ext (p.inl_desc ..).symm (q.inl_desc ..).symm
    · rw [H.inr_desc]
      exact hom_ext (p.inr_desc ..).symm (q.inr_desc ..).symm
  rw [e]
  exact ⟨hp, hq⟩

private def pairFlags (W : WaldhausenStructure C) (V : WaldhausenStructure D) (n : ℕ) :
    (S W n × S V n) ⥤ S (productWaldhausen W V) n where
  obj A := ⟨A.1.obj.prod' A.2.obj,
    fun i => Prod.ext (A.1.property.1 i) (A.2.property.1 i),
    fun i j k h l => ⟨A.1.property.2.1 i j k h l, A.2.property.2.1 i j k h l⟩,
    fun i j k h l => prod_pushout (A.1.property.2.2 i j k h l) (A.2.property.2.2 i j k h l)⟩
  map f := ⟨NatTrans.prod' f.1.hom f.2.hom⟩

private theorem pairFlags_exact (W : WaldhausenStructure C) (V : WaldhausenStructure D) (n : ℕ) :
    Exact (productWaldhausen (sWaldhausen W n) (sWaldhausen V n))
      (sWaldhausen (productWaldhausen W V) n) (pairFlags W V n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Waldhausen.zeroFlag_isZero (productWaldhausen W V) n
  · intro A B f h
    refine ⟨fun j => ⟨h.1.1 j, h.2.1 j⟩, fun i j hij => ?_⟩
    exact relative_prod _ (h.1.2 i j hij) (h.2.2 i j hij)
  · intro A B f h p
    exact ⟨h.1 p, h.2 p⟩
  · intro A B X P i f j k hi h
    have h₁ := Waldhausen.sPushout_isPointwise W n hi.1 (prod_pushout_fst h)
    have h₂ := Waldhausen.sPushout_isPointwise V n hi.2 (prod_pushout_snd h)
    apply IsPushout.of_map_of_faithful (ObjectProperty.ι (IsSObject (productWaldhausen W V)))
    exact IsPushout.of_forall_isPushout_app fun p => prod_pushout (h₁ p) (h₂ p)

private def stageProductIso (X Y : WaldhausenCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (verticalConstruction.simplicial.obj (productModel X Y)).obj n ≅
      productModel ((verticalConstruction.simplicial.obj X).obj n)
        ((verticalConstruction.simplicial.obj Y).obj n) where
  hom := productPair ((verticalConstruction.simplicial.map (productFst X Y)).app n)
    ((verticalConstruction.simplicial.map (productSnd X Y)).app n)
  inv := ⟨pairFlags X.structureData Y.structureData n.unop.len,
    pairFlags_exact X.structureData Y.structureData n.unop.len, rfl⟩
  hom_inv_id := Subtype.ext (by rfl)
  inv_hom_id := Subtype.ext (by rfl)

end ProductStages

section RealizedProducts

open scoped MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory (lift fst snd)

private def nerveProductMap (k : ℕ) (X Y : WaldhausenCat.{u}) :
    (verticalConstruction.nerve k).obj (productModel X Y) ⟶
      (verticalConstruction.nerve k).obj X ⊗ (verticalConstruction.nerve k).obj Y :=
  lift ((verticalConstruction.nerve k).map (productFst X Y))
    ((verticalConstruction.nerve k).map (productSnd X Y))

private theorem weakNerve_product_bijective (X Y : WaldhausenCat.{u}) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((nerveProductMap 0 X Y).app n) := by
  let J := Fin (n.unop.len + 1)
  let one := WideSubcategory X.structureData.weakEquivalences
  let two := WideSubcategory Y.structureData.weakEquivalences
  let both := WideSubcategory (productWaldhausen X.structureData Y.structureData).weakEquivalences
  let merge : one × two ⥤ both :=
    { obj := fun A => ⟨(A.1.obj, A.2.obj)⟩
      map := fun f => ⟨(f.1.hom, f.2.hom), f.1.property, f.2.property⟩ }
  let inverse : ((J ⥤ one) × (J ⥤ two)) → (J ⥤ both) := fun A => A.1.prod' A.2 ⋙ merge
  exact ⟨Function.LeftInverse.injective (g := inverse) (fun _ => rfl),
    Function.RightInverse.surjective (g := inverse) (fun _ => rfl)⟩

private theorem nerve_product_bijective (k : ℕ) (X Y : WaldhausenCat.{u}) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((nerveProductMap k X Y).app n) := by
  induction k generalizing X Y with
  | zero => exact weakNerve_product_bijective X Y n
  | succ k ih =>
    let F := verticalConstruction.nerve k
    let X' := (verticalConstruction.simplicial.obj X).obj n
    let Y' := (verticalConstruction.simplicial.obj Y).obj n
    let i := stageProductIso X Y n
    have eq : ((nerveProductMap (k + 1) X Y).app n : _ → _) =
        (((nerveProductMap k X' Y').app n : _ → _) ∘ ((F.mapIso i).hom.app n : _ → _)) := by
      funext x
      apply Prod.ext
      · change (F.map ((verticalConstruction.simplicial.map (productFst X Y)).app n)).app n x =
          (F.map (productFst X' Y')).app n ((F.map i.hom).app n x)
        have h : i.hom ≫ productFst X' Y' =
            (verticalConstruction.simplicial.map (productFst X Y)).app n := Subtype.ext (by rfl)
        exact (congrArg (fun f => (f.app n) x) ((F.map_comp _ _).symm.trans (congrArg F.map h))).symm
      · change (F.map ((verticalConstruction.simplicial.map (productSnd X Y)).app n)).app n x =
          (F.map (productSnd X' Y')).app n ((F.map i.hom).app n x)
        have h : i.hom ≫ productSnd X' Y' =
            (verticalConstruction.simplicial.map (productSnd X Y)).app n := Subtype.ext (by rfl)
        exact (congrArg (fun f => (f.app n) x) ((F.map_comp _ _).symm.trans (congrArg F.map h))).symm
    rw [eq]
    exact (ih X' Y').comp ((CategoryTheory.isIso_iff_bijective _).1 (inferInstanceAs (IsIso ((F.mapIso i).hom.app n))))

/-- The two actual projections give the homeomorphism to the compactly
generated product of the vertical realizations. -/
theorem verticalProductHomeomorph (k : ℕ) (X Y : WaldhausenCat.{u}) :
    ∃ e : (verticalConstruction.space k).obj (productModel X Y) ≃ₜ
        compactlyGeneratedProduct ((verticalConstruction.space k).obj X)
          ((verticalConstruction.space k).obj Y),
      ∀ x, e x = ((verticalConstruction.space k).map (productFst X Y) x,
        (verticalConstruction.space k).map (productSnd X Y) x) := by
  let F := verticalConstruction.nerve k
  let p := nerveProductMap k X Y
  have (n : SimplexCategoryᵒᵖ) : IsIso (p.app n) :=
    (CategoryTheory.isIso_iff_bijective _).2 (nerve_product_bijective k X Y n)
  have : IsIso p := NatIso.isIso_of_isIso_app p
  obtain ⟨e, he⟩ := Topology.realizationProduct (F.obj X) (F.obj Y)
  let E := (realization.mapIso (asIso p)).trans e
  refine ⟨TopCat.homeoOfIso E, fun x => ?_⟩
  change e.hom (realization.map p x) = _
  rw [he]
  refine Prod.ext ?_ ?_
  · have ef : p ≫ fst _ _ = F.map (productFst X Y) :=
      CartesianMonoidalCategory.lift_fst _ _
    exact congrArg (fun f => f x) ((realization.map_comp _ _).symm.trans (congrArg realization.map ef))
  · have es : p ≫ snd _ _ = F.map (productSnd X Y) :=
      CartesianMonoidalCategory.lift_snd _ _
    exact congrArg (fun f => f x) ((realization.map_comp _ _).symm.trans (congrArg realization.map es))

end RealizedProducts

section ExactInverses

open P202Specs.Topology (HasHomotopyInverse)

/-- A strict exact map equipped with a strict exact inverse up to natural isomorphism. -/
def HasExactInverse {X Y : WaldhausenCat.{u}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (f.val ⋙ g.val ≅ 𝟭 _) ∧ Nonempty (g.val ⋙ f.val ≅ 𝟭 _)

private def liftExactIso (L : VerticalConstruction.{u}) {X Y : WaldhausenCat.{u}}
    {f g : X ⟶ Y} (e : f.val ≅ g.val) (n : SimplexCategoryᵒᵖ) :
    ((L.simplicial.map f).app n).val ≅ ((L.simplicial.map g).app n).val :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (Functor.isoWhiskerLeft A.obj e))
    (fun {A B} φ => by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext p
      exact e.hom.naturality (φ.hom.app p))

private theorem stage_hasExactInverse (L : VerticalConstruction.{u})
    {X Y : WaldhausenCat.{u}} (f : X ⟶ Y) (hf : HasExactInverse f)
    (n : SimplexCategoryᵒᵖ) :
    HasExactInverse ((L.simplicial.map f).app n) := by
  obtain ⟨g, ⟨e₁⟩, ⟨e₂⟩⟩ := hf
  refine ⟨(L.simplicial.map g).app n, ⟨?_⟩, ⟨?_⟩⟩
  · exact liftExactIso L (f := f ≫ g) (g := 𝟙 X) e₁ n
  · exact liftExactIso L (f := g ≫ f) (g := 𝟙 Y) e₂ n

private def weakFunctorIso {X Y : WaldhausenCat.{u}} {f g : X ⟶ Y} (e : f.val ≅ g.val) :
    (weakCategory.map f).toFunctor ≅ (weakCategory.map g).toFunctor :=
  NatIso.ofComponents (fun A => WideSubcategory.isoMk (e.app A.obj)
    (Y.structureData.isomorphisms_le_weakEquivalences _ (e.app A.obj).isIso_hom)
    (Y.structureData.isomorphisms_le_weakEquivalences _ (e.app A.obj).isIso_inv))
    (fun {_A _B} φ => WideSubcategory.hom_ext _ (e.hom.naturality φ.hom))

private theorem diagonal_weak_of_rows {R S : SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (f : R ⟶ S) (h : ∀ n, IsWeakEquivalence (realization.map (f.app n)).hom) :
    IsWeakEquivalence (bisimplicialRealization.map (Functor.uncurry.map f)).hom := by
  let U := (Functor.currying (C := SimplexCategoryᵒᵖ) (D := SimplexCategoryᵒᵖ)
    (E := Type u)).unitIso
  let q := Functor.uncurry.map f
  apply Topology.bisimplicialWeakEquivalence q (Or.inl ?_)
  intro n
  let e := realization.mapIso ((U.app R).app n)
  let d := realization.mapIso ((U.app S).app n)
  let g := (TopologyBisimplicialSpec.realizedRows.map q).app n
  have hnat : realization.map (f.app n) ≫ d.hom = e.hom ≫ g := by
    have hh := NatTrans.congr_app (U.hom.naturality f) n
    exact (realization.map_comp _ _).symm.trans
      ((congrArg realization.map hh).trans (realization.map_comp _ _))
  have eq : g = e.inv ≫ realization.map (f.app n) ≫ d.hom := by
    rw [hnat, Iso.inv_hom_id_assoc]
  have eWE := P202.Topology.homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso e.symm)
  have dWE := P202.Topology.homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso d)
  have fWE := (Topology.whiteheadCompatibility _).1 (h n)
  apply (Topology.whiteheadCompatibility _).2
  change P202Specs.Topology.IsWeakHomotopyEquivalence g.hom
  rw [eq]
  exact P202.Topology.weakHomotopyEquivalence_comp _ _ eWE
    (P202.Topology.weakHomotopyEquivalence_comp _ _ fWE dWE)

/-- A Waldhausen equivalence with a strict exact inverse induces a weak
equivalence in every vertical realization. -/
theorem verticalEquivalence (L : VerticalConstruction.{u}) (k : ℕ)
    {X Y : WaldhausenCat.{u}} (f : X ⟶ Y) (hf : HasExactInverse f) :
    IsWeakEquivalence ((L.space k).map f).hom := by
  induction k generalizing X Y with
  | zero =>
    obtain ⟨g, ⟨e₁⟩, ⟨e₂⟩⟩ := hf
    let a := (weakCategory.map f).toFunctor
    let b := (weakCategory.map g).toFunctor
    have : a.IsEquivalence := Functor.IsEquivalence.mk' b
      (weakFunctorIso (f := f ≫ g) (g := 𝟙 X) e₁).symm
      (weakFunctorIso (f := g ≫ f) (g := 𝟙 Y) e₂)
    exact weak_of_homotopyInverse (Topology.classifyingEquivalence a.asEquivalence)
  | succ k ih =>
    let F := L.nerve k
    exact diagonal_weak_of_rows (Functor.whiskerRight (L.simplicial.map f) F) fun n =>
      ih ((L.simplicial.map f).app n) (stage_hasExactInverse L f hf n)

end ExactInverses

section VerticalHomotopies

private theorem spaceMap_comp (L : VerticalConstruction.{u}) (k : ℕ)
    {X Y Z : WaldhausenCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((L.space k).map (f ≫ g)).hom =
      ((L.space k).map g).hom.comp ((L.space k).map f).hom :=
  congrArg TopCat.Hom.hom ((L.space k).map_comp f g)

private theorem spaceMap_id (L : VerticalConstruction.{u}) (k : ℕ) (X : WaldhausenCat.{u}) :
    ((L.space k).map (𝟙 X)).hom = ContinuousMap.id _ :=
  congrArg TopCat.Hom.hom ((L.space k).map_id X)

private theorem leftInverse_homotopic {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {a : C(X, Y)} {s t : C(Y, X)}
    (hs : (s.comp a).Homotopic (ContinuousMap.id X))
    (ht : (a.comp t).Homotopic (ContinuousMap.id Y)) : s.Homotopic t := by
  have h₁ : s.Homotopic (s.comp (a.comp t)) := by
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl s).comp ht.symm
  have h₂ : (s.comp (a.comp t)).Homotopic t := by
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hs.comp (ContinuousMap.Homotopic.refl t)
  exact h₁.trans h₂

/-- An isomorphism of strict exact functors gives a homotopy on their actual
realized maps in every vertical degree. -/
private theorem verticalMap_homotopic (L : VerticalConstruction.{u}) (k : ℕ)
    {X Y : WaldhausenCat.{u}} {f g : X ⟶ Y} (e : f.val ≅ g.val) :
    ((L.space k).map f).hom.Homotopic ((L.space k).map g).hom := by
  let M := Waldhausen.IsomorphismArrows.model Y.structureData
  let J := WaldhausenCat.of M.structureData
  let s : Y ⟶ J := ⟨Waldhausen.IsomorphismArrows.identitySection, M.section_exact⟩
  let p₀ : J ⟶ Y := ⟨Waldhausen.IsomorphismArrows.source, M.source_exact⟩
  let p₁ : J ⟶ Y := ⟨Waldhausen.IsomorphismArrows.target, M.target_exact⟩
  let l : X ⟶ J := ⟨Waldhausen.IsomorphismArrows.lift e,
    Waldhausen.IsomorphismArrows.lift_exact M f.property g.property e⟩
  have h₀ : s ≫ p₀ = 𝟙 Y := Subtype.ext Waldhausen.IsomorphismArrows.section_source
  have h₁ : s ≫ p₁ = 𝟙 Y := Subtype.ext Waldhausen.IsomorphismArrows.section_target
  have he : HasExactInverse s :=
    ⟨p₀, ⟨eqToIso (congrArg Subtype.val h₀)⟩, Waldhausen.IsomorphismArrows.source_section_iso⟩
  let T := L.space k
  obtain ⟨v, _, hv⟩ := Topology.realizationWhitehead (X := (L.nerve k).obj Y)
    (Y := (L.nerve k).obj J) (T.map s).hom (verticalEquivalence L k s he)
  have r₀ : ((T.map p₀).hom.comp (T.map s).hom).Homotopic (ContinuousMap.id _) := by
    rw [← spaceMap_comp L k, h₀, spaceMap_id]
  have r₁ : ((T.map p₁).hom.comp (T.map s).hom).Homotopic (ContinuousMap.id _) := by
    rw [← spaceMap_comp L k, h₁, spaceMap_id]
  have hp : (T.map p₀).hom.Homotopic (T.map p₁).hom :=
    (leftInverse_homotopic r₀ hv).trans (leftInverse_homotopic r₁ hv).symm
  have hf : l ≫ p₀ = f := Subtype.ext (Waldhausen.IsomorphismArrows.lift_source e)
  have hg : l ≫ p₁ = g := Subtype.ext (Waldhausen.IsomorphismArrows.lift_target e)
  change (T.map f).hom.Homotopic (T.map g).hom
  rw [← hf, ← hg, spaceMap_comp, spaceMap_comp]
  exact hp.comp (ContinuousMap.Homotopic.refl (T.map l).hom)

end VerticalHomotopies

section QuotientComparison

open KTheoryFoundations.Specs.RelativeFlags (Relative Quotient ExtensionClosed IsQuotientDiagram)
open KTheoryFoundations.RelativeFlags (quotientBiproducts quotientExact exactWaldhausen
  subcategoryBiproducts subcategoryExact toStandardS fromStandardS)
open private zero_pushout_iff normalizationNaturalIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]

private def fromToStandardIso (A : ExactStructureData V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : ℕ) :
    fromStandardS A U hU h0 n ⋙ toStandardS A U hU h0 n ≅ 𝟭 _ := by
  letI := subcategoryBiproducts A U hU h0
  let W := exactWaldhausen (subcategoryExact A U hU h0)
  refine NatIso.ofComponents (fun X => ObjectProperty.isoMk _
    (Functor.isoWhiskerLeft X.obj (normalizationNaturalIso W).symm)) ?_
  intro X Y f
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  exact (normalizationNaturalIso W).inv.naturality (f.hom.app p)

private def toFromStandardIso (A : ExactStructureData V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : ℕ) :
    toStandardS A U hU h0 n ⋙ fromStandardS A U hU h0 n ≅ 𝟭 _ := by
  letI := subcategoryBiproducts A U hU h0
  let F := toStandardS A U hU h0 n
  have : F.IsEquivalence := RelativeFlags.toStandardS_isEquivalence A U hU h0 n
  exact Functor.fullyFaithfulCancelRight F (Functor.isoWhiskerLeft F (fromToStandardIso A U hU h0 n))

private theorem fromStandard_exact (A : ExactStructureData V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) (n : ℕ) :
    letI := subcategoryBiproducts A U hU h0
    let W := exactWaldhausen (subcategoryExact A U hU h0)
    Exact (sWaldhausen W n) (quotientModel A U hU h0 n) (fromStandardS A U hU h0 n) := by
  let := subcategoryBiproducts A U hU h0
  let := quotientBiproducts A U n hU h0
  let E := subcategoryExact A U hU h0
  let W := exactWaldhausen E
  let T := sWaldhausen W n
  let F := toStandardS A U hU h0 n
  let G := fromStandardS A U hU h0 n
  let Q := quotientExact A U n hU h0
  have : G.IsEquivalence := Functor.IsEquivalence.mk' F (fromToStandardIso A U hU h0 n).symm
    (toFromStandardIso A U hU h0 n)
  change Exact T (quotientModel A U hU h0 n) G
  refine ⟨G.map_isZero T.zeroIsZero, ?_, ?_, ?_⟩
  · intro X Y i hi
    let f := T.zeroIsZero.from_ X
    let := T.hasPushout i f hi
    let j := pushout.inl i f
    have H := Waldhausen.sPushout_isPointwise W n hi (IsPushout.of_hasPushout i f)
    have hh := (Waldhausen.relativeOnSubquotients W n hi).1
    have pointwise (p : Ar n) :
        ∃ w : i.hom.app p ≫ j.hom.app p = 0,
          E.IsConflation (ShortComplex.mk _ _ w) := by
      have hz : IsZero (T.zero.obj.obj p) := W.zeroIsZero
      have w : i.hom.app p ≫ j.hom.app p = 0 :=
        (H p).w.trans (by rw [hz.eq_of_tgt (f.hom.app p) 0, zero_comp])
      exact ⟨w, E.conflation_of_isCokernel (hh p) ((zero_pushout_iff hz w).mp (H p)).some⟩
    have hzero : G.map i ≫ G.map j = 0 := by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext p
      exact U.ι.congr_map ((pointwise p).choose)
    refine ⟨G.obj _, G.map j, hzero, ?_⟩
    intro p
    exact (pointwise p).choose_spec
  · intro X Y i hi
    have (p : Ar n) : IsIso (i.hom.app p) := hi p
    have : IsIso ((ObjectProperty.ι (IsSObject W)).map i) :=
      NatIso.isIso_of_isIso_app i.hom
    have : IsIso i := isIso_of_reflects_iso i (ObjectProperty.ι (IsSObject W))
    exact G.map_isIso (f := i)
  · intro X Y Z P i f j k _ h
    exact h.map G

/-- The diagram of exact quotient flags is equivalent to the standard
(S_j U) diagram in all positive vertical spaces. -/
theorem standardQuotientSpaces (A : ExactStructureData V) (U : ObjectProperty V)
    (hU : ExtensionClosed A U) (h0 : U (0 : V)) :
    StandardQuotientSpaces (relativeModels A U hU h0) verticalConstruction := by
  let := subcategoryBiproducts A U hU h0
  let E := subcategoryExact A U hU h0
  let W := exactWaldhausen E
  refine ⟨subcategoryBiproducts A U hU h0, E, W, RelativeFlags.standardProjection A U hU h0,
    (fun _ => Iff.rfl), ⟨rfl, rfl, rfl⟩,
    (fun n => RelativeFlags.toStandardS_isEquivalence A U hU h0 n.unop.len), ?_, ?_⟩
  · intro n X
    let D := (KTheoryFoundations.Specs.RelativeFlags.liftQuotient A U n.unop.len).obj X
    change Nonempty (D ≅ D ⋙ normalizeZeros W)
    exact ⟨Functor.isoWhiskerLeft D (normalizationNaturalIso W)⟩
  · intro n
    let j := n.unop.len
    let R := quotientModel A U hU h0 j
    let G := fromStandardS A U hU h0 j
    let f := standardQuotientMap A U hU h0 n
    have hG : Exact (sWaldhausen W j) R G := fromStandard_exact A U hU h0 j
    refine ⟨f, rfl, fun k => ?_⟩
    apply verticalEquivalence _ _ _
    let g : (verticalConstruction.simplicial.obj (WaldhausenCat.of W)).obj n ⟶
        (relativeModels A U hU h0).quotients.obj n :=
      ⟨G ⋙ normalizeZeros R, exactComposite hG (normalize_isExact R), ite_eq_left hG.1⟩
    let η := Functor.isoWhiskerLeft G (normalizationNaturalIso R)
    exact ⟨g, ⟨(Functor.isoWhiskerLeft f.val η).symm.trans (toFromStandardIso A U hU h0 j)⟩,
      ⟨(Functor.isoWhiskerRight η f.val).symm.trans (fromToStandardIso A U hU h0 j)⟩⟩

end QuotientComparison

section ChangingBasepoint

open P202Specs.Topology (PointedMap HigherPi CubeMap cubeMap cubeClass MovingCubeHomotopy
  higherInduced componentMap IsWeakHomotopyEquivalence)
open P202.Topology (higherInducedFormula higherInduced_comp componentMap_comp
  cubeClass_surjective)

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem higher_bijective_of_path (f : C(X, Y)) (n : ℕ) {x x' : X}
    (γ : Path x x') (h : Function.Bijective
      (higherInduced n (⟨f, rfl⟩ : PointedMap X Y x (f x)))) :
    Function.Bijective (higherInduced n (⟨f, rfl⟩ : PointedMap X Y x' (f x'))) := by
  let F : PointedMap X Y x (f x) := ⟨f, rfl⟩
  let F' : PointedMap X Y x' (f x') := ⟨f, rfl⟩
  let d := P202.Topology.CubeCollar.equiv (n := n) γ
  let e := P202.Topology.CubeCollar.equiv (n := n) (γ.map f.continuous)
  have eq : (⇑(higherInduced n F') ∘ ⇑d) = (⇑e ∘ ⇑(higherInduced n F)) := by
    funext z
    obtain ⟨a, rfl⟩ := cubeClass_surjective z
    let b := P202.Topology.CubeCollar.cube γ a
    let H := P202.Topology.CubeCollar.lift γ a
    let K : MovingCubeHomotopy (γ.map f.continuous) (cubeMap F a) (cubeMap F' b) :=
      { toContinuousMap := f.comp H.toContinuousMap
        map_zero_left := fun t => congrArg f (H.toHomotopy.apply_zero t)
        map_one_left := fun t => congrArg f (H.toHomotopy.apply_one t)
        boundary := fun t z hz => congrArg f (H.boundary t z hz) }
    exact (P202.Topology.CubeCollar.class_eq_of_moving K).symm
  exact (Function.Bijective.of_comp_iff (higherInduced n F') d.bijective).mp (eq ▸ (e.bijective.comp h))

open P202Specs.Topology (PathComponents) in
private theorem weak_cancel_source (g : C(X, Y)) (f : C(Y, Z))
    (hg : IsWeakEquivalence g) (hfg : IsWeakEquivalence (f.comp g)) :
    IsWeakEquivalence f := by
  have hg := (Topology.whiteheadCompatibility _).1 hg
  have hfg := (Topology.whiteheadCompatibility _).1 hfg
  apply (Topology.whiteheadCompatibility _).2
  constructor
  · apply (Function.Bijective.of_comp_iff (componentMap f) hg.1).mp
    simpa only [componentMap_comp] using hfg.1
  · intro n y
    obtain ⟨c, hc⟩ := hg.1.2 (Quotient.mk _ y)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have γ : Joined (g x) y := Quotient.exact hc
    let G : PointedMap X Y x (g x) := ⟨g, rfl⟩
    let F : PointedMap Y Z (g x) (f (g x)) := ⟨f, rfl⟩
    have h := hfg.2 n x
    change Function.Bijective (higherInduced n (F.comp G)) at h
    simp only [higherInduced_comp, MonoidHom.coe_comp] at h
    exact higher_bijective_of_path f n γ.somePath
      ((Function.Bijective.of_comp_iff (higherInduced n F) (hg.2 n x)).mp h)

end ChangingBasepoint

section FiberSquares

private theorem weak_fiberMap_of_constantComparison
    {X Y X' Y' Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(X', Y')} (a : C(X, X')) (b : C(Y, Y')) (h : b.comp f = g.comp a)
    (y : Y) (z : Y') (hz : b y = z)
    (c : C(Z, HomotopyFiber f y)) (d : C(Z, HomotopyFiber g z))
    (hc : IsWeakEquivalence c) (hd : IsWeakEquivalence d)
    (hcomm : ∀ x, HEq (fiberMap a b h y (c x)) (d x)) :
    IsWeakEquivalence (fiberMap a b h y) := by
  subst z
  let p := fiberMap a b h y
  have e : p.comp c = d := ContinuousMap.ext fun x => eq_of_heq (hcomm x)
  exact weak_cancel_source c p hc (e.symm ▸ hd)

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
  {A : ExactStructureData V} {U : ObjectProperty V}

/-- Once constants identify the zero fibers, the actual horizontal transition
squares are homotopy cartesian in every positive vertical degree. -/
theorem verticalFibers_of_constantComparison (M : RelativeModels A U)
    (L : VerticalConstruction.{u}) (k : ℕ)
    (hc : ∀ n, IsWeakEquivalence (constantFiberMap M L (k + 1) n)) :
    VerticalFibers M L (k + 1) := by
  let T := L.space (k + 1)
  have conn (n : SimplexCategoryᵒᵖ) : PathConnectedSpace (T.obj (M.quotients.obj n)) :=
    verticalPathConnected L k _
  refine ⟨constantFiberMap M L (k + 1), fun _ _ => ⟨rfl, rfl⟩,
    fun n => ⟨conn n, hc n⟩, ?_⟩
  intro m n α
  obtain ⟨h, hz, hcom⟩ := constantFiberMap_naturality M L (k + 1) α
  let y := L.basepoint (k + 1) (M.quotients.obj m)
  let z := L.basepoint (k + 1) (M.quotients.obj n)
  let a := (T.map (M.relative.map α)).hom
  let b := (T.map (M.quotients.map α)).hom
  have hb : IsWeakEquivalence (fiberMap a b h y) :=
    weak_fiberMap_of_constantComparison a b h y z hz _ _ (hc m) (hc n) hcom
  exact ⟨h, all_fiberMaps_weak_of_one a b h y (conn m) hb, hz, hcom⟩

end FiberSquares

section SplitSum

open KTheoryFoundations.Waldhausen.FlagAdditivitySpec (familyProjection)
open KTheoryFoundations.Waldhausen.RelativeCofibrationSpec (middle)
open private family_pushout from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations
open private normalizationNaturalIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

private def twoTermFamily (X : WaldhausenCat.{u}) : WaldhausenCat.{u} :=
  WaldhausenCat.of (Waldhausen.familyWaldhausen X.structureData (Fin 2))

private def twoTerms {X Y : WaldhausenCat.{u}} (f g : X ⟶ Y) : X ⟶ twoTermFamily Y :=
  let a : Fin 2 → (X ⟶ Y) := Fin.cases f (fun _ => g)
  ⟨Functor.pi' (fun i => (a i).val),
    ⟨(Waldhausen.familyWaldhausen Y.structureData (Fin 2)).zeroIsZero.of_iso
      (eqToIso (funext fun i => (a i).property.2)),
      fun {_ _} h hh i => (a i).property.1.2.1 h hh,
      fun {_ _} h hh i => (a i).property.1.2.2.1 h hh,
      fun {_ _ _ _ _ _ _ _} h sq => family_pushout
        (fun i => (a i).property.1.2.2.2 h sq)⟩,
    funext fun i => (a i).property.2⟩

private def splitMiddle (X : WaldhausenCat.{u}) : twoTermFamily X ⟶ X := by
  let W := X.structureData
  let T := sWaldhausen W 2
  let P := Waldhausen.familyWaldhausen W (Fin 2)
  let F := Waldhausen.splitFlag W 2
  have hF := Waldhausen.splitFlag_isExact P T ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    ⟨rfl, rfl, rfl⟩
  have hM := Waldhausen.evalS_exact W 2 T ⟨rfl, rfl, rfl⟩ (row (2 : Fin 3))
  exact ⟨(F ⋙ normalizeZeros T) ⋙ middle W,
    exactComposite (exactComposite hF (normalize_isExact T)) hM,
    (congrArg (middle W).obj (ite_eq_left hF.1)).trans rfl⟩

private abbrev middleSlot (t : Fin 2) :
    KTheoryFoundations.Waldhausen.RelativeCofibrationSpec.summands (row (2 : Fin 3)) :=
  ⟨t, Nat.zero_le _, t.isLt⟩

set_option backward.isDefEq.respectTransparency false in
private def splitMiddleInclusion (X : WaldhausenCat.{u}) (i : Fin 2) :
    familyProjection X.carrier i ⟶ (splitMiddle X).val where
  app A := (Waldhausen.splitFlag_data X.structureData 2).ι A _ (middleSlot i) ≫
    (KTheoryFoundations.Waldhausen.RelativeCofibrationSpec.middle X.structureData).map
      (normalizationIso (sWaldhausen X.structureData 2)
        ((Waldhausen.splitFlag X.structureData 2).obj A)).hom
  naturality A B f := by
    let W := X.structureData
    let F := Waldhausen.splitFlag W 2
    let T := sWaldhausen W 2
    let m := middle W
    let E := Functor.isoWhiskerRight (Functor.isoWhiskerLeft F (normalizationNaturalIso T)) m
    have h := (Waldhausen.splitFlag_data W 2).naturality f (row (2 : Fin 3)) (middleSlot i)
    let sA := (Waldhausen.splitFlag_data W 2).ι A _ (middleSlot i)
    let sB := (Waldhausen.splitFlag_data W 2).ι B _ (middleSlot i)
    change f i ≫ (sB ≫ E.hom.app B) = (sA ≫ E.hom.app A) ≫ ((F ⋙ normalizeZeros T) ⋙ m).map f
    calc
      _ = (sA ≫ (F ⋙ m).map f) ≫ E.hom.app B :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ E.hom.app B) h.symm)
      _ = _ := by
        rw [Category.assoc, Category.assoc]
        exact congrArg (sA ≫ ·) (E.hom.naturality f)

set_option backward.isDefEq.respectTransparency false in
private def splitMiddle_colimit (X : WaldhausenCat.{u}) (A : (Fin 2 → X.carrier)) :
    IsColimit (BinaryCofan.mk ((splitMiddleInclusion X 0).app A)
      ((splitMiddleInclusion X 1).app A)) := by
  let W := X.structureData
  let F := Waldhausen.splitFlag W 2
  let T := sWaldhausen W 2
  let D := Waldhausen.splitFlag_data W 2
  let p := row (2 : Fin 3)
  let e := (middle W).mapIso (normalizationIso T (F.obj A))
  let slot := D.ι A p
  let h := D.isColimit A p
  let extend {S : X.carrier} (l : A 0 ⟶ S) (r : A 1 ⟶ S) :=
    Cofan.mk S (fun t : KTheoryFoundations.Waldhausen.RelativeCofibrationSpec.summands p =>
      Fin.cases (motive := fun j => A j ⟶ S) l
        (fun j => eqToHom (congrArg (fun i : Fin 1 => A i.succ) (Subsingleton.elim j 0)) ≫ r) t.val)
  refine BinaryCofan.IsColimit.mk _ (fun l r => e.inv ≫ h.desc (extend l r)) ?_ ?_ ?_
  · intro S s t
    rw [BinaryCofan.mk_inl]
    change (slot (middleSlot 0) ≫ e.hom) ≫ e.inv ≫ _ = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact h.fac _ ⟨middleSlot 0⟩
  · intro S s t
    rw [BinaryCofan.mk_inr]
    change (slot (middleSlot 1) ≫ e.hom) ≫ e.inv ≫ _ = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hh := h.fac (extend s t) ⟨middleSlot 1⟩
    change slot (middleSlot 1) ≫ h.desc (extend s t) = eqToHom _ ≫ t at hh
    simpa only [eqToHom_refl, Category.id_comp] using hh
  · intro S s t m hl hr
    apply (cancel_epi e.hom).1
    simp only [Iso.hom_inv_id_assoc]
    apply h.hom_ext
    rintro ⟨⟨i, hi⟩⟩
    rw [h.fac]
    fin_cases i
    · change slot (middleSlot 0) ≫ e.hom ≫ m = s
      exact (Category.assoc _ _ _).symm.trans hl
    · change slot (middleSlot 1) ≫ e.hom ≫ m =
        eqToHom (congrArg (fun i : Fin 1 => A i.succ) (Subsingleton.elim (0 : Fin 1) 0)) ≫ t
      change (slot (middleSlot 1) ≫ e.hom) ≫ m = t at hr
      simpa only [Category.assoc, eqToHom_refl, Category.id_comp] using hr

end SplitSum

section RealizedAdditivity

open KTheoryFoundations.Waldhausen.FlagAdditivitySpec
open KTheoryFoundations.Specs.RelativeFlags (ExtensionClosed)

private def exact_map_coproduct {X Y : WaldhausenCat.{u}} (f : X ⟶ Y)
    {A B P : X.carrier} (i : A ⟶ P) (j : B ⟶ P)
    (h : IsColimit (BinaryCofan.mk i j)) :
    IsColimit (BinaryCofan.mk (f.val.map i) (f.val.map j)) := by
  let W := X.structureData
  let m := W.zeroIsZero.isInitial.to A
  let n := W.zeroIsZero.isInitial.to B
  have sq : IsPushout m n i j := IsPushout.of_is_coproduct' h W.zeroIsZero.isInitial
  have sq' := f.property.1.2.2.2 (W.cofibration_from_zero A m) sq
  exact isCoproductOfIsInitialIsPushout _ _ _ _ f.property.1.1.isInitial sq'.isColimit

private theorem coproduct_left_isIso {X : Type u} [Category.{u} X] {A B P : X}
    {i : A ⟶ P} {j : B ⟶ P} (h : IsColimit (BinaryCofan.mk i j)) (hz : IsZero B) : IsIso i :=
  ⟨⟨BinaryCofan.IsColimit.desc h (𝟙 A) (hz.to_ A),
    BinaryCofan.IsColimit.inl_desc h _ _, by
      apply BinaryCofan.IsColimit.hom_ext h
      · simp only [BinaryCofan.mk_inl]
        have eq : i ≫ BinaryCofan.IsColimit.desc h (𝟙 A) (hz.to_ A) = 𝟙 A :=
          BinaryCofan.IsColimit.inl_desc h _ _
        rw [← Category.assoc, eq, Category.id_comp]
        exact (Category.comp_id i).symm
      · exact hz.eq_of_src _ _⟩⟩

private theorem coproduct_right_isIso {X : Type u} [Category.{u} X] {A B P : X}
    {i : A ⟶ P} {j : B ⟶ P} (h : IsColimit (BinaryCofan.mk i j)) (hz : IsZero A) : IsIso j :=
  coproduct_left_isIso (BinaryCofan.isColimitFlip h) hz

private def familyIsoOfProjections {X Y : WaldhausenCat.{u}} {f g : X ⟶ Y}
    {E : X.carrier ⥤ (Fin 2 → Y.carrier)}
    (e₁ : f.val ≅ E ⋙ familyProjection Y.carrier 0)
    (e₂ : g.val ≅ E ⋙ familyProjection Y.carrier 1) :
    (twoTerms f g).val ≅ E := by
  apply NatIso.pi'
  intro i
  refine Fin.cases (motive := fun j => (twoTerms f g).val ⋙ familyProjection Y.carrier j ≅
    E ⋙ familyProjection Y.carrier j) e₁ (fun j => ?_) i
  have e : j = 0 := Subsingleton.elim _ _
  subst j
  exact e₂

private theorem oneSpace_homotopic {X Y : WaldhausenCat.{u}} {f g : X ⟶ Y}
    (e : f.val ≅ g.val) :
    ((verticalConstruction.space 1).map f).hom.Homotopic
      ((verticalConstruction.space 1).map g).hom :=
  realizedMapStrict_homotopic f.property.1 g.property.1 f.property.2 g.property.2 e

local notation "ExactSequence" =>
  _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence

/-- The data of the four exact flag functors that persist at a vertical stage. -/
private structure SplitSequence (X Q R : WaldhausenCat.{u}) where
  evaluation : R ⟶ X
  quotient : R ⟶ Q
  constant : X ⟶ R
  sectionFlag : Q ⟶ R
  constant_eval : constant ≫ evaluation = 𝟙 X
  section_quotient : sectionFlag ≫ quotient = 𝟙 Q
  section_eval_zero : ∀ x, IsZero ((sectionFlag ≫ evaluation).val.obj x)
  constant_quotient_zero : ∀ x, IsZero ((constant ≫ quotient).val.obj x)
  inclusion : (evaluation ≫ constant).val ⟶ (𝟙 R : R ⟶ R).val
  projection : (𝟙 R : R ⟶ R).val ⟶ (quotient ≫ sectionFlag).val
  exactness : ExactSequence R.structureData R.structureData
    (F' := underlyingExact (evaluation ≫ constant)) (F := underlyingExact (𝟙 R))
    (F'' := underlyingExact (quotient ≫ sectionFlag)) inclusion projection

private abbrev verticalStage (n : SimplexCategoryᵒᵖ) : WaldhausenCat.{u} ⥤ WaldhausenCat.{u} :=
  verticalConstruction.simplicial ⋙ (CategoryTheory.evaluation _ _).obj n

private theorem stage_map_obj_isZero (n : SimplexCategoryᵒᵖ) {X Y : WaldhausenCat.{u}}
    (f : X ⟶ Y) (h : ∀ x, IsZero (f.val.obj x)) (a : ((verticalStage n).obj X).carrier) :
    IsZero (((verticalStage n).map f).val.obj a) := by
  let W := Y.structureData
  let b : S W n.unop.len := ((verticalStage n).map f).val.obj a
  have hz (p : Ar n.unop.len) : IsZero (b.obj.obj p) := h (a.obj.obj p)
  let e : b.obj ≅ (zeroFlag W n.unop.len).obj :=
    NatIso.ofComponents (fun p => (hz p).iso W.zeroIsZero) (fun {p q} _ => (hz p).eq_of_src _ _)
  exact (Waldhausen.zeroFlag_isZero W n.unop.len).of_iso (ObjectProperty.isoMk _ e)

set_option backward.isDefEq.respectTransparency false in
private def SplitSequence.stage {X Q R : WaldhausenCat.{u}} (D : SplitSequence X Q R)
    (n : SimplexCategoryᵒᵖ) :
    SplitSequence ((verticalStage n).obj X) ((verticalStage n).obj Q) ((verticalStage n).obj R) := by
  let T := verticalStage n
  let W := R.structureData
  let F := underlyingExact (D.evaluation ≫ D.constant)
  let G := underlyingExact (𝟙 R)
  let H := underlyingExact (D.quotient ≫ D.sectionFlag)
  let zF := (D.evaluation ≫ D.constant).property.2
  let zG := (𝟙 R : R ⟶ R).property.2
  let zH := (D.quotient ≫ D.sectionFlag).property.2
  let i := Waldhausen.VerticalExactSequenceSpec.mapTransformation (F := F) (G := G)
    D.inclusion zF zG n.unop.len
  let p := Waldhausen.VerticalExactSequenceSpec.mapTransformation (F := G) (G := H)
    D.projection zG zH n.unop.len
  refine
    { evaluation := T.map D.evaluation
      quotient := T.map D.quotient
      constant := T.map D.constant
      sectionFlag := T.map D.sectionFlag
      constant_eval := ?_
      section_quotient := ?_
      section_eval_zero := ?_
      constant_quotient_zero := ?_
      inclusion := i
      projection := p
      exactness := ?_ }
  · rw [← T.map_comp, D.constant_eval, T.map_id]
  · rw [← T.map_comp, D.section_quotient, T.map_id]
  · intro a
    exact stage_map_obj_isZero n (D.sectionFlag ≫ D.evaluation) D.section_eval_zero a
  · intro a
    exact stage_map_obj_isZero n (D.constant ≫ D.quotient) D.constant_quotient_zero a
  · exact Waldhausen.VerticalExactSequence.map_exactSequence W W n.unop.len
      (T.obj R).structureData (T.obj R).structureData (verticalConstruction.relative R _)
      (verticalConstruction.relative R _) (F := F) (G := G) (H := H)
      D.inclusion D.projection D.exactness zF zG zH
      (verticalConstruction.mapExact (D.evaluation ≫ D.constant) _)
      (verticalConstruction.mapExact (𝟙 R) _)
      (verticalConstruction.mapExact (D.quotient ≫ D.sectionFlag) _)

private def splitFlags {X Q R : WaldhausenCat.{u}} (c : X ⟶ R) (j : Q ⟶ R) :
    productModel X Q ⟶ R :=
  twoTerms (productFst X Q ≫ c) (productSnd X Q ≫ j) ≫ splitMiddle R

private theorem splitFlags_coproduct {X Q R : WaldhausenCat.{u}} (c : X ⟶ R) (j : Q ⟶ R) :
    ∃ (i₁ : (productFst X Q).val ⋙ c.val ⟶ (splitFlags c j).val)
      (i₂ : (productSnd X Q).val ⋙ j.val ⟶ (splitFlags c j).val),
      ∀ p, Nonempty (IsColimit (BinaryCofan.mk (i₁.app p) (i₂.app p))) := by
  let p := (twoTerms (productFst X Q ≫ c) (productSnd X Q ≫ j)).val
  exact ⟨Functor.whiskerLeft p (splitMiddleInclusion R 0),
    Functor.whiskerLeft p (splitMiddleInclusion R 1),
    fun x => ⟨splitMiddle_colimit R (p.obj x)⟩⟩

private theorem splitFlags_evaluation_iso {X Q R : WaldhausenCat.{u}} (D : SplitSequence X Q R) :
    Nonempty ((𝟭 (productModel X Q).carrier) ≅
      (splitFlags D.constant D.sectionFlag ≫ productPair D.evaluation D.quotient).val) := by
  let P := productModel X Q
  let e := D.evaluation
  let q := D.quotient
  obtain ⟨i, j, h⟩ := splitFlags_coproduct D.constant D.sectionFlag
  let l := Functor.whiskerRight i e.val
  let r := Functor.whiskerRight j q.val
  have hl (p : P.carrier) : IsIso (l.app p) :=
    coproduct_left_isIso (exact_map_coproduct e _ _ (h p).some) (D.section_eval_zero p.2)
  have hr (p : P.carrier) : IsIso (r.app p) :=
    coproduct_right_isIso (exact_map_coproduct q _ _ (h p).some) (D.constant_quotient_zero p.1)
  have hl' : IsIso l := NatIso.isIso_of_isIso_app l
  have hr' : IsIso r := NatIso.isIso_of_isIso_app r
  let el := Functor.isoWhiskerLeft (productFst X Q).val
    (eqToIso (congrArg Subtype.val D.constant_eval).symm)
  let er := Functor.isoWhiskerLeft (productSnd X Q).val
    (eqToIso (congrArg Subtype.val D.section_quotient).symm)
  let L := el.trans (asIso l)
  let R := er.trans (asIso r)
  refine ⟨{ hom := NatTrans.prod' L.hom R.hom
            inv := NatTrans.prod' L.inv R.inv
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · exact NatTrans.ext (funext fun x => CategoryTheory.Prod.hom_ext
      (L.app x).hom_inv_id (R.app x).hom_inv_id)
  · exact NatTrans.ext (funext fun x => CategoryTheory.Prod.hom_ext
      (L.app x).inv_hom_id (R.app x).inv_hom_id)

private theorem splitComparison_one (hQ : QuotientFunctorExact.{u})
    (hAdd : RealizedFlagAdditivity.{u}) {X Q R : WaldhausenCat.{u}}
    (D : SplitSequence X Q R) :
    IsWeakEquivalence
      ((verticalConstruction.space 1).map (productPair D.evaluation D.quotient)).hom := by
  let d := productPair D.evaluation D.quotient
  let s := splitFlags D.constant D.sectionFlag
  let T := verticalConstruction.space 1
  obtain ⟨e⟩ := splitFlags_evaluation_iso D
  have hr : ((T.map d).hom.comp (T.map s).hom).Homotopic (ContinuousMap.id _) := by
    rw [← spaceMap_comp verticalConstruction 1, ← spaceMap_id verticalConstruction 1]
    exact oneSpace_homotopic (f := s ≫ d) (g := 𝟙 _) e.symm
  obtain ⟨ends, he, ze, ⟨e₁⟩, ⟨e₂⟩, H⟩ := realized_sequence_splitSum hQ hAdd
    (D.evaluation ≫ D.constant) (D.quotient ≫ D.sectionFlag)
    D.inclusion D.projection D.exactness
  let a : R ⟶ twoTermFamily R := ⟨ends, he, ze⟩
  let w := twoTerms (D.evaluation ≫ D.constant) (D.quotient ≫ D.sectionFlag)
  have en : w.val ≅ a.val := familyIsoOfProjections e₁ e₂
  let a₁ := productFst X Q ≫ D.constant
  let a₂ := productSnd X Q ≫ D.sectionFlag
  have ep : d.val ⋙ (twoTerms a₁ a₂).val ≅ w.val := by
    apply NatIso.pi'
    intro i
    refine Fin.cases (motive := fun j =>
      (d.val ⋙ (twoTerms a₁ a₂).val) ⋙ familyProjection R.carrier j ≅
        w.val ⋙ familyProjection R.carrier j) (Iso.refl _) (fun j => ?_) i
    have ej : j = 0 := Subsingleton.elim _ _
    subst j
    exact Iso.refl _
  have h := oneSpace_homotopic (f := d ≫ s) (g := a ≫ splitMiddle R)
    (Functor.isoWhiskerRight (ep.trans en) (splitMiddle R).val)
  have hv : (T.map (a ≫ splitMiddle R)).hom.Homotopic (ContinuousMap.id _) := by
    rw [spaceMap_comp verticalConstruction 1]
    have hs : (T.map (splitMiddle R)).hom = realizedSplitSum R.structureData :=
      realizedMapStrict_comp _ _ _ _
    rw [hs]
    exact H
  have hl : ((T.map s).hom.comp (T.map d).hom).Homotopic (ContinuousMap.id _) := by
    rw [← spaceMap_comp verticalConstruction 1]
    exact h.trans hv
  exact weak_of_homotopyInverse ⟨(T.map s).hom, hl, hr⟩

private theorem splitComparison_weak (hQ : QuotientFunctorExact.{u})
    (hAdd : RealizedFlagAdditivity.{u}) (k : ℕ) {X Q R : WaldhausenCat.{u}}
    (D : SplitSequence X Q R) :
    IsWeakEquivalence
      ((verticalConstruction.space (k + 1)).map (productPair D.evaluation D.quotient)).hom := by
  induction k generalizing X Q R with
  | zero => exact splitComparison_one hQ hAdd D
  | succ k ih =>
    let T := verticalConstruction.space (k + 1)
    let d := productPair D.evaluation D.quotient
    apply diagonal_weak_of_rows (Functor.whiskerRight (verticalConstruction.simplicial.map d)
      (verticalConstruction.nerve (k + 1)))
    intro n
    let F := verticalStage n
    let e := stageProductIso X Q n
    let d' := productPair (D.stage n).evaluation (D.stage n).quotient
    have h : F.map d ≫ e.hom = d' := Subtype.ext (by rfl)
    have he : F.map d = d' ≫ e.inv := by
      rw [← h, Category.assoc, e.hom_inv_id]
      exact (Category.comp_id (F.map d)).symm
    change IsWeakEquivalence (T.map (F.map d)).hom
    rw [he, spaceMap_comp verticalConstruction (k + 1)]
    apply (Topology.whiteheadCompatibility _).2
    exact P202.Topology.weakHomotopyEquivalence_comp _ _
      ((Topology.whiteheadCompatibility _).1 (ih (D.stage n)))
      (P202.Topology.homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso (T.mapIso e.symm)))

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
  (A : ExactStructureData V) (U : ObjectProperty V) (hU : ExtensionClosed A U) (h0 : U (0 : V))

private def relativeSplitSequence (n : SimplexCategoryᵒᵖ) :
    let M := relativeModels A U hU h0
    SplitSequence (WaldhausenCat.of M.ambient) (M.quotients.obj n) (M.relative.obj n) := by
  let M := relativeModels A U hU h0
  refine
    { evaluation := M.evaluation n
      quotient := M.projection.app n
      constant := M.constants.app n
      sectionFlag := M.sectionFlag n
      constant_eval := constant_eval A U hU h0 n
      section_quotient := section_projection A U M n
      section_eval_zero := RelativeFlags.initial_zero_evaluation A U n.unop.len
      constant_quotient_zero := ?_
      inclusion := RelativeFlags.includeConstant A U n.unop.len h0
      projection := RelativeFlags.project A U n.unop.len
      exactness := flagExactSequence A U hU h0 n }
  intro x
  have e := congrArg (fun F : V ⥤ _ => F.obj x) (M.constant_quotient n.unop.len)
  exact (M.target n.unop.len).zeroIsZero.of_iso (eqToIso e)

/-- The actual evaluation and quotient give the relative flag product, with
inverse the realized sum of the constant and initial-zero flags. -/
theorem verticalProduct (hQ : QuotientFunctorExact.{u}) (hAdd : RealizedFlagAdditivity.{u})
    (k : ℕ) (n : SimplexCategoryᵒᵖ) :
    VerticalProduct (relativeModels A U hU h0) verticalConstruction (k + 1) n := by
  let M := relativeModels A U hU h0
  let X := WaldhausenCat.of M.ambient
  let Q := M.quotients.obj n
  let R := M.relative.obj n
  let f := productFst X Q
  let g := productSnd X Q
  let d := productPair (M.evaluation n) (M.projection.app n)
  let s := splitFlags (M.constants.app n) (M.sectionFlag n)
  let T := verticalConstruction.space (k + 1)
  obtain ⟨E, hE⟩ := verticalProductHomeomorph (k + 1) X Q
  have hi : (productWaldhausen M.ambient (M.target n.unop.len)).weakEquivalences =
      MorphismProperty.isomorphisms (V × KTheoryFoundations.Specs.RelativeFlags.Quotient A U n.unop.len) := by
    ext P P' k
    change (M.ambient.weakEquivalences k.1 ∧ (M.target n.unop.len).weakEquivalences k.2) ↔ IsIso k
    rw [M.ambient_model.2.2, (M.target_model n.unop.len).2.2]
    exact (CategoryTheory.isIso_prod_iff (P := P.1) (Q := P'.1) (S := P.2) (T := P'.2)).symm
  let a := (⟨E, E.continuous⟩ : C(_, _)).comp (T.map d).hom
  let b := (T.map s).hom.comp (⟨E.symm, E.symm.continuous⟩ : C(_, _))
  let D := relativeSplitSequence A U hU h0 n
  have hright : ((T.map d).hom.comp (T.map s).hom).Homotopic (ContinuousMap.id _) := by
    obtain ⟨e⟩ := splitFlags_evaluation_iso D
    rw [← spaceMap_comp verticalConstruction (k + 1), ← spaceMap_id verticalConstruction (k + 1)]
    exact verticalMap_homotopic verticalConstruction (k + 1) (f := s ≫ d) (g := 𝟙 _) e.symm
  have hwd : IsWeakEquivalence (T.map d).hom := splitComparison_weak hQ hAdd k D
  obtain ⟨t, ht, _⟩ := Topology.realizationWhitehead
    (X := (verticalConstruction.nerve (k + 1)).obj R)
    (Y := (verticalConstruction.nerve (k + 1)).obj (productModel X Q)) (T.map d).hom hwd
  have hs : (T.map s).hom.Homotopic t := (leftInverse_homotopic ht hright).symm
  have hleft : ((T.map s).hom.comp (T.map d).hom).Homotopic (ContinuousMap.id _) :=
    (hs.comp (ContinuousMap.Homotopic.refl (T.map d).hom)).trans ht
  have hba : (b.comp a).Homotopic (ContinuousMap.id _) := by
    have h : b.comp a = (T.map s).hom.comp (T.map d).hom := by
      ext z
      exact congrArg (T.map s) (E.symm_apply_apply (T.map d z))
    exact h ▸ hleft
  have hab : (a.comp b).Homotopic (ContinuousMap.id _) := by
    let E' : C(_, _) := ⟨E, E.continuous⟩
    let E'' : C(_, _) := ⟨E.symm, E.symm.continuous⟩
    have h : (a.comp b).Homotopic
        ((E'.comp (ContinuousMap.id (T.obj (productModel X Q)))).comp E'') :=
      ((ContinuousMap.Homotopic.refl E').comp hright).comp (ContinuousMap.Homotopic.refl E'')
    have h₂ : (E'.comp (ContinuousMap.id _)).comp E'' = ContinuousMap.id _ := by
      ext z
      exact E.apply_symm_apply z
    rwa [h₂] at h
  refine ⟨productWaldhausen M.ambient (M.target n.unop.len), f, g, s, rfl, rfl, ?_, hi,
    splitFlags_coproduct (M.constants.app n) (M.sectionFlag n), E, hE, a, ?_,
    weak_of_homotopyInverse ⟨b, hba, hab⟩, hba, hab⟩
  · intro P P' k
    rfl
  · intro x
    rw [show a x = E (T.map d x) from rfl, hE]
    exact Prod.ext (congrArg (fun k => k x) (Functor.map_comp T d f)).symm
      (congrArg (fun k => k x) (Functor.map_comp T d g)).symm

/-- The product comparison in one unlooped vertical direction. -/
theorem oneVerticalProduct (hQ : QuotientFunctorExact.{u}) (hAdd : RealizedFlagAdditivity.{u})
    (n : SimplexCategoryᵒᵖ) :
    VerticalProduct (relativeModels A U hU h0) verticalConstruction 1 n :=
  verticalProduct A U hU h0 hQ hAdd 0 n

end RealizedAdditivity

section ConstantFiberEquivalence

open P202Specs.Topology (HasHomotopyInverse)
open KTheoryFoundations.Specs.RelativeFlags (ExtensionClosed)

variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
  (A : ExactStructureData V) (U : ObjectProperty V) (hU : ExtensionClosed A U) (h0 : U (0 : V))

private theorem constantFiberMap_weak (k : ℕ) (n : SimplexCategoryᵒᵖ)
    (h : VerticalProduct (relativeModels A U hU h0) verticalConstruction k n) :
    IsWeakEquivalence (constantFiberMap (relativeModels A U hU h0) verticalConstruction k n) := by
  let M := relativeModels A U hU h0
  let T := verticalConstruction.space k
  let X := T.obj (WaldhausenCat.of M.ambient)
  let B := T.obj (M.quotients.obj n)
  let b : B := verticalConstruction.basepoint k (M.quotients.obj n)
  let f := (T.map (M.projection.app n)).hom
  let e := (T.map (M.evaluation n)).hom
  let c := constantFiberMap M verticalConstruction k n
  obtain ⟨W, fst, snd, split, _, _, _, _, _, E, _, a, ha, _, ha₁, ha₂⟩ := h
  have haInv : HasHomotopyInverse a := ⟨_, ha₁, ha₂⟩
  let q := Topology.ProductPathFibers.productSnd X B
  have hq : (ContinuousMap.id B).comp f = q.comp a := by
    ext x
    exact (congrArg Prod.snd (ha x)).symm
  let p := fiberMap a (ContinuousMap.id B) hq b
  let r := (Topology.ProductPathFibers.productFst X B).comp (fiberProjection q b)
  have hp : IsWeakEquivalence p := Topology.ProductPathFibers.fiberMap_weak a haInv hq b
  have hr : IsWeakEquivalence r := Topology.ProductPathFibers.productFiberProjection_weak X B b
  have hv : P202Specs.Topology.IsWeakHomotopyEquivalence (r.comp p) :=
    P202.Topology.weakHomotopyEquivalence_comp p r
      ((Topology.whiteheadCompatibility p).1 hp) ((Topology.whiteheadCompatibility r).1 hr)
  have hc : (r.comp p).comp c = ContinuousMap.id X := by
    calc
      _ = (e.comp (fiberProjection f b)).comp c := by
        ext x
        exact congrArg Prod.fst (ha (c x).val.1)
      _ = ContinuousMap.id X := constantFiberMap_retracted A U hU h0 verticalConstruction k n
  apply (Topology.whiteheadCompatibility c).2
  apply P202.Topology.weakHomotopyEquivalence_of_comp c (r.comp p) hv
  rw [hc]
  exact P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl X)

end ConstantFiberEquivalence

/-- Relative flags split after every positive vertical S-realization, and their
constant flags identify the zero fibers of the horizontal quotient diagram. -/
theorem relativeFlagFibers : Statement.{u} := by
  intro V _ _ _ A U hU hz
  have h0 := RelativeFlags.contains_chosen_zero A U hU hz
  let M := relativeModels A U hU h0
  refine ⟨verticalConstruction, M, standardQuotientSpaces A U hU h0, fun k => ?_⟩
  have hP (n : SimplexCategoryᵒᵖ) : VerticalProduct M verticalConstruction (k + 1) n :=
    verticalProduct A U hU h0 Waldhausen.quotientFunctorExact Waldhausen.realizedFlagAdditivity k n
  exact ⟨hP, verticalFibers_of_constantComparison M verticalConstruction k
    (fun n => constantFiberMap_weak A U hU h0 (k + 1) n (hP n))⟩

end KTheoryFoundations.RelativeFlagFibers

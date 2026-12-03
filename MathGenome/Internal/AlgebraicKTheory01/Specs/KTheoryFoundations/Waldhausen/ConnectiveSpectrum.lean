import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.LocalizedFlagAdditivity
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BarDelooping
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRealization
import Mathlib.CategoryTheory.Localization.Construction

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace KTheoryFoundations.Waldhausen.ConnectiveSpectrumSpec

open SConstructionSpec (S restrict mapSStrict zeroFlag strictMap_zeroFlag normalizedObj
  normalizeZeros normalize_isExact KSpace KBasepoint KMap realizedS realizedBasepoint)
open TopologyModelSpec
open RelativeCofibrationSpec (IsRelativeStructure pointwiseFamily)
open ReducedBarSpec (ReducedSimplicialBar IsSegal)

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact
local notation "Relative" => _root_.Specs.KTheoryFoundations.Waldhausen.isRelativeCofibration

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The flag models and exactness results supplied by the relative S-construction. -/
class RelativeSModels where
  flags : LocalizedFlagAdditivitySpec.FlagModels.{u}
  relativeOnSubquotients : RelativeCofibrationSpec.RelativeOnSubquotients.{u,u}
  pushoutIsPointwise : RelativeCofibrationSpec.PushoutIsPointwise.{u,u}
  evalExact : RelativeCofibrationSpec.EvalExact.{u,u}
  restrictExact : RelativeCofibrationSpec.RestrictExact.{u,u}
  zeroUnique : SConstructionSpec.SZeroUnique.{u,u}

/-- Put the zero and two morphism properties in the defining fields of the structure. -/
private def withData {C : Type u} [Category.{u} C] (W : WaldhausenStructure C)
    (z : C) (cof weak : MorphismProperty C)
    (hz : W.zero = z) (hc : W.cofibrations = cof) (hw : W.weakEquivalences = weak) :
    WaldhausenStructure C where
  zero := z
  zeroIsZero := hz ▸ W.zeroIsZero
  cofibrations := cof
  weakEquivalences := weak
  cofibrations_comp := hc ▸ W.cofibrations_comp
  weakEquivalences_comp := hw ▸ W.weakEquivalences_comp
  isomorphisms_le_cofibrations := hc ▸ W.isomorphisms_le_cofibrations
  isomorphisms_le_weakEquivalences := hw ▸ W.isomorphisms_le_weakEquivalences
  cofibration_from_zero := by subst z; subst cof; exact W.cofibration_from_zero
  hasPushout := by subst cof; exact W.hasPushout
  cofibration_of_isPushout := by subst cof; exact W.cofibration_of_isPushout
  gluing := by subst cof; subst weak; exact W.gluing

variable [M : RelativeSModels.{u}]

/-- The relative structure on actual quotient diagrams, with literal zero flags. -/
def relativeStructure {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ) :
    WaldhausenStructure (S W n) :=
  let F := M.flags W n
  withData F.relative (zeroFlag W n) (RelativeCofibrationSpec.cofibrations W n)
    (SConstructionSpec.isWeak W) F.isRelative.1 F.isRelative.2.1 F.isRelative.2.2

/-- The componentwise structure on finite families. -/
def familyStructure {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ) :
    WaldhausenStructure (Fin n → C) :=
  let F := M.flags W n
  withData F.family (fun _ => W.zero) (fun _ _ f => ∀ t, W.cofibrations (f t))
    (fun _ _ f => ∀ t, W.weakEquivalences (f t))
    F.isPointwise.1 (funext fun _ => funext fun _ => funext fun f => propext (F.isPointwise.2.1 _ _ f))
    (funext fun _ => funext fun _ => funext fun f => propext (F.isPointwise.2.2 _ _ f))

/-- A chosen interval coproduct functor with the split flag incidence maps. -/
abbrev splitFlagModel {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) (n : ℕ) :
    (Fin n → C) ⥤ S W n :=
  (M.flags W n).split

omit M in
private theorem identityExact {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) :
    Exact W W (𝟭 C) :=
  ⟨W.zeroIsZero, fun {_ _} _ h => h, fun {_ _} _ h => h, fun {_ _ _ _ _ _ _ _} _ h => h⟩

/-- Exact functors act on relative quotient flags by postcomposition. -/
theorem mapS_exact {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D}
    {F : C ⥤ D} (hF : Exact W V F) (h₀ : F.obj W.zero = V.zero) (n : ℕ) :
    Exact (relativeStructure W n) (relativeStructure V n) (mapSStrict W V F hF h₀ n) := by
  refine ⟨(strictMap_zeroFlag W V F hF h₀ n).symm ▸ (relativeStructure V n).zeroIsZero,
    ?_, fun {_ _} f hf p => hF.2.2.1 _ (hf p), ?_⟩
  · intro A B f hf
    refine ⟨fun j => hF.2.1 _ (hf.1 j), fun i j h => ?_⟩
    obtain ⟨P, a, b, hp, hc⟩ := hf.2 i j h
    have hp' := hF.2.2.2 (A.property.2.1 0 i j (Fin.zero_le i) h.le) hp
    refine ⟨F.obj P, F.map a, F.map b, hp', ?_⟩
    have he : hp'.desc _ _ (RelativeCofibrationSpec.horizontalSquare
        ((mapSStrict W V F hF h₀ n).map f) (Fin.zero_le i) h.le).w =
        F.map (hp.desc _ _ (RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le i) h.le).w) := by
      apply hp'.hom_ext
      · rw [hp'.inl_desc, ← F.map_comp, hp.inl_desc]
        rfl
      · rw [hp'.inr_desc, ← F.map_comp, hp.inr_desc]
        rfl
    rw [he]
    exact hF.2.1 _ hc
  · intro A B X P i f j k hi h
    apply IsPushout.of_map_of_faithful (ObjectProperty.ι (SConstructionSpec.IsSObject V))
    apply IsPushout.of_forall_isPushout_app
    intro p
    exact hF.2.2.2 ((M.relativeOnSubquotients W n hi).1 p) (M.pushoutIsPointwise W n hi h p)

/-- The bundle used to iterate the relative (S)-construction in a fixed small universe. -/
structure WaldhausenCat where
  carrier : Type u
  category : Category.{u} carrier
  waldhausen : @WaldhausenStructure carrier category

attribute [instance] WaldhausenCat.category

abbrev WaldhausenCat.of {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) :
    WaldhausenCat.{u} := ⟨C, inferInstance, W⟩

/-- Functors preserving the chosen zero literally act on the chosen-zero diagrams. -/
structure StrictExact (C D : WaldhausenCat.{u}) where
  functor : C.carrier ⥤ D.carrier
  exactness : Exact C.waldhausen D.waldhausen functor
  zero : functor.obj C.waldhausen.zero = D.waldhausen.zero

omit M in
@[ext]
theorem StrictExact.ext_functor {C D : WaldhausenCat.{u}} {f g : StrictExact C D}
    (h : f.functor = g.functor) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category.{u} WaldhausenCat.{u} where
  Hom := StrictExact
  id C := ⟨𝟭 C.carrier, identityExact C.waldhausen, rfl⟩
  comp f g := ⟨f.functor ⋙ g.functor, SConstructionSpec.exactComposite f.exactness g.exactness,
    (congrArg g.functor.obj f.zero).trans g.zero⟩
  id_comp _ := StrictExact.ext_functor rfl
  comp_id _ := StrictExact.ext_functor rfl
  assoc _ _ _ := StrictExact.ext_functor rfl

/-- A normalized representative of any exact Waldhausen functor. -/
def normalizedExact {C D : WaldhausenCat.{u}} (F : C.carrier ⥤ D.carrier)
    (hF : Exact C.waldhausen D.waldhausen F) : C ⟶ D :=
  ⟨F ⋙ normalizeZeros D.waldhausen, SConstructionSpec.exactComposite hF
    (normalize_isExact D.waldhausen), ite_eq_left hF.1⟩

def sLevel (n : ℕ) : WaldhausenCat.{u} ⥤ WaldhausenCat.{u} where
  obj C := .of (relativeStructure C.waldhausen n)
  map {C D} f := ⟨mapSStrict C.waldhausen D.waldhausen f.functor f.exactness f.zero n,
    mapS_exact f.exactness f.zero n,
    strictMap_zeroFlag C.waldhausen D.waldhausen f.functor f.exactness f.zero n⟩
  map_id _ := StrictExact.ext_functor rfl
  map_comp _ _ := StrictExact.ext_functor rfl

def sRestriction {m n : SimplexCategory} (α : m ⟶ n) :
    sLevel.{u} n.len ⟶ sLevel m.len where
  app C := ⟨restrict C.waldhausen α,
    M.restrictExact C.waldhausen α _ _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, rfl⟩
  naturality _ _ _ := StrictExact.ext_functor rfl

def simplicialWaldhausen : SimplexCategoryᵒᵖ ⥤ (WaldhausenCat.{u} ⥤ WaldhausenCat.{u}) where
  obj n := sLevel n.unop.len
  map f := sRestriction f.unop
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev weakCategory (C : WaldhausenCat.{u}) := WideSubcategory C.waldhausen.weakEquivalences

def weakCategories : WaldhausenCat.{u} ⥤ Cat.{u,u} where
  obj C := Cat.of (weakCategory C)
  map {_C _D} f := Functor.toCatHom
    { obj X := ⟨f.functor.obj X.obj⟩
      map g := ⟨f.functor.map g.hom, f.exactness.2.2.1 _ g.property⟩
      map_id _ := WideSubcategory.hom_ext _ (f.functor.map_id _)
      map_comp _ _ := WideSubcategory.hom_ext _ (f.functor.map_comp _ _) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- One outer (S)-direction with values in any functorial simplicial model. -/
def sRows (T : WaldhausenCat.{u} ⥤ SSet.{u}) :
    WaldhausenCat.{u} ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{u}) where
  obj C := simplicialWaldhausen ⋙ (evaluation _ _).obj C ⋙ T
  map {C D} f :=
    { app n := T.map ((sLevel n.unop.len).map f)
      naturality m n α := by
        change T.map ((sRestriction α.unop).app C) ≫ _ = _ ≫
          T.map ((sRestriction α.unop).app D)
        rw [← T.map_comp, ← T.map_comp, NatTrans.naturality] }
  map_id C := by
    ext n : 1
    change T.map ((sLevel n.unop.len).map (𝟙 C)) = 𝟙 _
    rw [(sLevel n.unop.len).map_id, T.map_id]
  map_comp f g := by
    ext n : 1
    change T.map ((sLevel n.unop.len).map (f ≫ g)) = _ ≫ _
    rw [Functor.map_comp, Functor.map_comp]

/-- The diagonal of the iterated nerve of weak equivalences in the relative
(S)-construction. The index counts the number of (S)-directions. -/
def iteratedNerve (r : ℕ) : WaldhausenCat.{u} ⥤ SSet.{u} :=
  Nat.rec (weakCategories ⋙ nerveFunctor)
    (fun _ T => sRows T ⋙ Functor.uncurry ⋙ bisimplicialDiagonal) r

/-- Iterated realization of the actual relative (S)-construction, in the common
diagonal model. -/
abbrev iteratedRealization (r : ℕ) : WaldhausenCat.{u} ⥤ TopCat.{u} :=
  iteratedNerve r ⋙ realization

/-- The quotient diagrams in the next (S)-direction. All operators restrict
both ends of each interval, so consecutive edges combine into the entire block
between their two images, with repeats giving the zero block. -/
abbrev iteratedRows (r : ℕ) := sRows (iteratedNerve.{u} r)

def chosenVertex : (r : ℕ) → (C : WaldhausenCat.{u}) → ((iteratedNerve r).obj C) _⦋0⦌
  | 0, C => nerveEquiv.symm (⟨C.waldhausen.zero⟩ : weakCategory C)
  | r + 1, C => chosenVertex r ((sLevel 0).obj C)

abbrev iteratedBasepoint (r : ℕ) (C : WaldhausenCat.{u}) :
    (iteratedRealization r).obj C := vertex (chosenVertex r C)

/-- A strict finite family of copies of the input with componentwise Waldhausen data. -/
abbrev family (C : WaldhausenCat.{u}) (n : ℕ) : WaldhausenCat.{u} :=
  .of (familyStructure C.waldhausen n)

/-- The exact functor that evaluates one interval of a flag. -/
def intervalEvaluation (C : WaldhausenCat.{u}) {n : ℕ} (p : SConstructionSpec.Ar n) :
    (sLevel n).obj C ⟶ C :=
  ⟨RelativeCofibrationSpec.eval C.waldhausen p, M.evalExact C.waldhausen n _ ⟨rfl, rfl, rfl⟩ p,
    rfl⟩

abbrev oneEvaluation (C : WaldhausenCat.{u}) : (sLevel 1).obj C ⟶ C :=
  intervalEvaluation C (FlagAdditivitySpec.successiveInterval (0 : Fin 1))

omit M in
private theorem subsingletonHomOfTrivial (C : WaldhausenCat.{u})
    (h : ∀ X : C.carrier, X = C.waldhausen.zero) (X Y : C.carrier) :
    Subsingleton (X ⟶ Y) :=
  ⟨fun f g => (h X ▸ C.waldhausen.zeroIsZero : IsZero X).eq_of_src f g⟩

private theorem sLevel_trivial (C : WaldhausenCat.{u}) (n : ℕ)
    (h : ∀ X : C.carrier, X = C.waldhausen.zero) :
    ∀ X : ((sLevel n).obj C).carrier, X = ((sLevel n).obj C).waldhausen.zero := by
  intro X
  apply ObjectProperty.FullSubcategory.ext
  refine CategoryTheory.Functor.ext (fun p => h (X.obj.obj p)) (fun p q _ => ?_)
  exact (subsingletonHomOfTrivial C h _ _).elim _ _

private theorem iteratedNerve_trivial (r : ℕ) (C : WaldhausenCat.{u})
    (h : ∀ X : C.carrier, X = C.waldhausen.zero) (m : SimplexCategoryᵒᵖ) :
    Subsingleton (((iteratedNerve r).obj C).obj m) := by
  induction r generalizing C with
  | zero =>
    constructor
    intro x y
    change ComposableArrows (weakCategory C) m.unop.len at x y
    refine CategoryTheory.Functor.ext (fun j => ?_) (fun i j _ => ?_)
    · exact congrArg WideSubcategory.mk ((h (x.obj j).obj).trans (h (y.obj j).obj).symm)
    · apply WideSubcategory.hom_ext
      exact (subsingletonHomOfTrivial C h _ _).elim _ _
  | succ r ih =>
    exact ih ((sLevel m.unop.len).obj C) (sLevel_trivial C _ h)

private theorem iteratedNerve_const_exists (r : ℕ) (C : WaldhausenCat.{u})
    (m : SimplexCategoryᵒᵖ) : Nonempty (((iteratedNerve r).obj C).obj m) := by
  induction r generalizing C with
  | zero => exact ⟨(Functor.const _).obj (⟨C.waldhausen.zero⟩ : weakCategory C)⟩
  | succ r ih => exact ih ((sLevel m.unop.len).obj C)

/-- The actual outer (S)-direction is reduced, since every entry of a zero-length
flag belongs to its literal chosen zero diagram. -/
def iteratedBar (r : ℕ) (C : WaldhausenCat.{u}) : ReducedSimplicialBar.{u} where
  rows := (iteratedRows r).obj C
  zeroUnique m :=
    let h := iteratedNerve_trivial r ((sLevel 0).obj C) (M.zeroUnique C.waldhausen) m
    ⟨⟨(iteratedNerve_const_exists r ((sLevel 0).obj C) m).some⟩, fun p => h.elim p _⟩

abbrev iteratedBarMap (r : ℕ) {C D : WaldhausenCat.{u}} (f : C ⟶ D) :
    (iteratedBar r C).rows ⟶ (iteratedBar r D).rows :=
  (iteratedRows r).map f

local instance barOneCompactlyGenerated (r : ℕ) (C : WaldhausenCat.{u}) :
    CompactlyGeneratedSpace ((ReducedBarSpec.realizedRows (iteratedBar r C)).space.obj
      (op ⦋1⦌)) :=
  ReducedBarSpec.kification_cg _

abbrev realizedBar (r : ℕ) (C : WaldhausenCat.{u}) :=
  ReducedBarSpec.realizedRows (iteratedBar r C)

abbrev barTotal (r : ℕ) (C : WaldhausenCat.{u}) :=
  ReducedBarSpec.realize (realizedBar r C).space

abbrev barTotalMap (r : ℕ) {C D : WaldhausenCat.{u}} (f : C ⟶ D) :
    barTotal r C ⟶ barTotal r D :=
  ReducedBarSpec.realizeMap (ReducedBarSpec.realizedRowsMap (iteratedBarMap r f))

/-- The bar and diagonal realization models are naturally based homeomorphic. -/
structure BarComparison (r : ℕ) where
  homeo : ∀ C : WaldhausenCat.{u}, barTotal r C ≃ₜ (iteratedRealization (r + 1)).obj C
  based : ∀ C, homeo C (ReducedBarSpec.basepoint (realizedBar r C)) =
    iteratedBasepoint (r + 1) C
  natural : ∀ {C D} (f : C ⟶ D) (x : barTotal r C),
    homeo D (barTotalMap r f x) = (iteratedRealization (r + 1)).map f (homeo C x)

/-- The corresponding based map from one-flags to the preceding (S)-realization. -/
def realizedOneEvaluation (r : ℕ) (C : WaldhausenCat.{u}) :
    C((realizedBar r C).space.obj (op ⦋1⦌), (iteratedRealization r).obj C) :=
  ⟨(iteratedRealization r).map (oneEvaluation C),
    ReducedBarSpec.continuous_from_kification ((iteratedRealization r).map (oneEvaluation C)).hom.continuous⟩

/-- Cutting a simplicial operator down to any consecutive edge gives the corresponding
interval, including an empty interval when the two vertices have equal images. -/
def IteratedIntervalOperators : Prop :=
  ∀ (r : ℕ) (C : WaldhausenCat.{u}) {m n : SimplexCategory} (α : m ⟶ n) (i : Fin m.len),
    let p := SConstructionSpec.arMap α (FlagAdditivitySpec.successiveInterval i)
    (iteratedBar r C).rows.map α.op ≫
      (iteratedBar r C).rows.map (SimplexCategory.mkOfSucc i).op ≫
      (iteratedNerve r).map (oneEvaluation C) =
      (iteratedNerve r).map (intervalEvaluation C p)

/-- Each coherent bar is the actual outer (S)-direction, with its canonical
Segal and edge-loop comparisons, and agrees with the given diagonal model. -/
def IteratedBarDelooping : Prop :=
  (∀ r : ℕ, Nonempty (BarComparison.{u} r)) ∧
  ∀ (r : ℕ) (C : WaldhausenCat.{u}),
    IsSegal (iteratedBar (r + 1) C) ∧ BarDeloopingSpec.IsGrouplike (iteratedBar (r + 1) C) ∧
    PathConnectedSpace ((iteratedRealization (r + 1)).obj C) ∧
    IsWeakEquivalence (realizedOneEvaluation (r + 1) C) ∧
    IsWeakEquivalence (ReducedBarSpec.completionUnit (realizedBar (r + 1) C))

/-- The (i)-th block collects precisely the summands between the images of the
endpoints of the (i)-th edge. These are the interval objects of the split flag. -/
def splitBlocks {C : Type u} [Category.{u} C] (W : WaldhausenStructure C)
    {m n : SimplexCategory} (α : m ⟶ n) : (Fin n.len → C) ⥤ (Fin m.len → C) :=
  CategoryTheory.Functor.pi' fun i =>
    splitFlagModel W n.len ⋙ RelativeCofibrationSpec.eval W
      (SConstructionSpec.arMap α (FlagAdditivitySpec.successiveInterval i))

/-- Restricting a split flag agrees by the coproduct isomorphism with the split
flag of consecutive blocks. This includes dropping end blocks and inserting
the zero object at a repetition. -/
def CoherentSplitFlags : Prop :=
  ∀ {C : Type u} [Category.{u} C] (W : WaldhausenStructure C)
    {m n : SimplexCategory} (α : m ⟶ n),
    Nonempty (splitFlagModel W n.len ⋙ restrict W α ≅ splitBlocks W α ⋙ splitFlagModel W m.len)

/-- The split section is inverse up to homotopy after every positive number
of inner (S)-directions. Both functors use the actual chosen quotient diagrams. -/
def IteratedSplitComparison : Prop :=
  ∀ (C : WaldhausenCat.{u}) (n r : ℕ),
    ∃ (hQ : Exact ((sLevel n).obj C).waldhausen (family C n).waldhausen
          (FlagAdditivitySpec.successiveQuotients C.waldhausen n))
      (hF : Exact (family C n).waldhausen ((sLevel n).obj C).waldhausen
          (splitFlagModel C.waldhausen n)),
      let q : (sLevel n).obj C ⟶ family C n :=
        ⟨FlagAdditivitySpec.successiveQuotients C.waldhausen n, hQ, rfl⟩
      let s : family C n ⟶ (sLevel n).obj C := normalizedExact (splitFlagModel C.waldhausen n) hF
      let Q := ((iteratedRealization (r + 1)).map q).hom
      let S := ((iteratedRealization (r + 1)).map s).hom
      IsWeakEquivalence Q ∧
        (S.comp Q).HomotopicRel (ContinuousMap.id _) {iteratedBasepoint (r + 1) ((sLevel n).obj C)} ∧
        (Q.comp S).HomotopicRel (ContinuousMap.id _) {iteratedBasepoint (r + 1) (family C n)}

/-- The unlooped and looped flag comparisons and the functor form of additivity
use the successive quotients and split section of the flag additivity model. -/
def SpectrumAdditivity : Prop :=
  FlagAdditivitySpec.QuotientFunctorExact.{u} ∧
  FlagAdditivitySpec.RealizationOfFamily.{u} ∧
  FlagAdditivitySpec.KSpaceOfFamily.{u} ∧
  FlagAdditivitySpec.RealizedFlagAdditivity.{u} ∧
  FlagAdditivitySpec.LoopedFlagAdditivity.{u} ∧
  FlagAdditivitySpec.ExactFunctorAdditivity.{u}

/-- The spectrum levels start with the prescribed Waldhausen (K)-space. -/
def spectrumSpace (C : WaldhausenCat.{u}) (r : ℕ) : TopCat.{u} :=
  Nat.casesOn r (TopCat.of (KSpace C.waldhausen))
    (fun k => (iteratedRealization (k + 1)).obj C)

def spectrumBasepoint (C : WaldhausenCat.{u}) (r : ℕ) : spectrumSpace C r :=
  Nat.casesOn (motive := fun r => spectrumSpace C r) r (KBasepoint C.waldhausen)
    (fun k => iteratedBasepoint (k + 1) C)

private theorem chosenVertex_map (r : ℕ) {C D : WaldhausenCat.{u}} (f : C ⟶ D) :
    ((iteratedNerve r).map f).app _ (chosenVertex r C) = chosenVertex r D := by
  induction r generalizing C D with
  | zero =>
    change (nerveMap ((weakCategories.map f).toFunctor)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (⟨C.waldhausen.zero⟩ : weakCategory C)) =
      ComposableArrows.mk₀ (⟨D.waldhausen.zero⟩ : weakCategory D)
    rw [nerveMap_app_mk₀]
    exact congrArg (fun x => ComposableArrows.mk₀ (⟨x⟩ : weakCategory D)) f.zero
  | succ r ih => exact ih ((sLevel 0).map f)

/-- Actual based maps on the iterated realizations. -/
def iteratedBasedMap (r : ℕ) {C D : WaldhausenCat.{u}} (f : C ⟶ D) :
    BasedMap (iteratedBasepoint r C) (iteratedBasepoint r D) where
  map := ((iteratedRealization r).map f).hom
  point := by
    change realization.map ((iteratedNerve r).map f) (vertex (chosenVertex r C)) = _
    unfold vertex
    rw [← TopCat.comp_app, ← realization.map_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun x => vertex x) (chosenVertex_map r f)

/-- Strict exact functors act at level zero by the same loop map as C08 and
at positive levels by the iterated (S)-maps. -/
def spectrumMap {C D : WaldhausenCat.{u}} (f : C ⟶ D) (r : ℕ) :
    BasedMap (spectrumBasepoint C r) (spectrumBasepoint D r) := by
  cases r with
  | zero =>
    exact SConstructionSpec.KMapStrict C.waldhausen D.waldhausen f.functor f.exactness f.zero
  | succ r => exact iteratedBasedMap (r + 1) f

/-- For each successive positive level the structure map is the adjoint
edge-loop comparison, transferred along the one-flag equivalence. -/
def ConnectiveSpectrum : Prop :=
  ∃ (s : ∀ (C : WaldhausenCat.{u}) (r : ℕ),
      BasedMap (spectrumBasepoint C r) (loopBasepoint (spectrumBasepoint C (r + 1)))),
    (∀ C r, IsWeakEquivalence (s C r).map) ∧
    (∀ C : WaldhausenCat.{u}, spectrumSpace C 1 = realizedS C.waldhausen) ∧
    (∀ (C : WaldhausenCat.{u}) r, PathConnectedSpace (spectrumSpace C (r + 1))) ∧
    (∀ (C : WaldhausenCat.{u}) r d, d < r → Subsingleton (PiSucc d (spectrumBasepoint C (r + 1)))) ∧
    (∀ C, (s C 0).map = ContinuousMap.id (KSpace C.waldhausen)) ∧
    (∀ {C D : WaldhausenCat.{u}} (f : C ⟶ D) r,
      ((loopMap (spectrumMap f (r + 1))).map.comp (s C r).map).HomotopicRel
        ((s D r).map.comp (spectrumMap f r).map) {spectrumBasepoint C r}) ∧
    ∃ (e : ∀ r : ℕ, BarComparison.{u} r),
      ∀ C (r : ℕ),
        ((s C (r + 1)).map.comp (realizedOneEvaluation (r + 1) C)).HomotopicRel
          ((loopMap (⟨(e (r + 1)).homeo C, (e (r + 1)).based C⟩ :
            BasedMap (ReducedBarSpec.basepoint (realizedBar (r + 1) C))
              (iteratedBasepoint (r + 2) C))).map.comp
                (ReducedBarSpec.completionUnit (realizedBar (r + 1) C)))
          {ReducedBarSpec.monoidalUnit (realizedBar (r + 1) C)}

/-- Ordinary exact functors use the zero-normalized representative. Their spectrum
maps compose up to based homotopy and induce exactly the C08 functor at level zero. -/
def NormalizedSpectrumFunctoriality : Prop :=
  (∀ (C : WaldhausenCat.{u}) (r : ℕ),
    (spectrumMap (normalizedExact (𝟭 C.carrier) (identityExact C.waldhausen)) r).map.HomotopicRel
      (ContinuousMap.id (spectrumSpace C r)) {spectrumBasepoint C r}) ∧
  (∀ {C D E : WaldhausenCat.{u}} (F : C.carrier ⥤ D.carrier) (G : D.carrier ⥤ E.carrier)
    (hF : Exact C.waldhausen D.waldhausen F) (hG : Exact D.waldhausen E.waldhausen G) (r : ℕ),
    (spectrumMap (normalizedExact (F ⋙ G) (SConstructionSpec.exactComposite hF hG)) r).map.HomotopicRel
      ((spectrumMap (normalizedExact G hG) r).map.comp (spectrumMap (normalizedExact F hF) r).map)
      {spectrumBasepoint C r}) ∧
  (∀ {C D : WaldhausenCat.{u}} (F : C.carrier ⥤ D.carrier)
    (hF : Exact C.waldhausen D.waldhausen F),
    spectrumMap (normalizedExact F hF) 0 = KMap C.waldhausen D.waldhausen F hF)

/-- Compare the split diagram to the actual flag rows, followed by change of
Waldhausen category along the exact equivalence used for strictification. -/
def splitBarRowsMap {D C : WaldhausenCat.{u}} {B : SimplexCategoryᵒᵖ ⥤ WaldhausenCat.{u}}
    (s : B ⟶ simplicialWaldhausen ⋙ (evaluation _ _).obj D) (p : D ⟶ C) (r : ℕ) :
    B ⋙ iteratedNerve r ⟶ (iteratedRows r).obj C :=
  Functor.whiskerRight s (iteratedNerve r) ≫ (iteratedRows r).map p

/-- A strict simplicial model for the split coproduct bar, together with the
comparison of its realized rows and total realization to the actual flags. -/
def StrictSplitBarComparison : Prop :=
  ∀ C : WaldhausenCat.{u},
    ∃ (D : WaldhausenCat.{u}) (l : C ⟶ D) (p : D ⟶ C),
      Nonempty (l.functor ⋙ p.functor ≅ 𝟭 C.carrier) ∧
      Nonempty (p.functor ⋙ l.functor ≅ 𝟭 D.carrier) ∧
      ∃ (B : SimplexCategoryᵒᵖ ⥤ WaldhausenCat.{u})
        (e : ∀ n : SimplexCategory, B.obj (op n) ≅ family D n.len)
        (s : B ⟶ simplicialWaldhausen ⋙ (evaluation _ _).obj D),
        (∀ n, Nonempty ((e n).inv.functor ⋙ (s.app (op n)).functor ≅
          splitFlagModel D.waldhausen n.len)) ∧
        (∀ {m n : SimplexCategory} (α : m ⟶ n),
          Nonempty (((e n).inv ≫ B.map α.op ≫ (e m).hom).functor ≅
            splitBlocks D.waldhausen α)) ∧
        ∀ r : ℕ,
          ∃ h₀ : ∀ m, Nonempty (Unique (((B ⋙ iteratedNerve (r + 1)).obj (op ⦋0⦌)).obj m)),
            let X : ReducedSimplicialBar.{u} := ⟨B ⋙ iteratedNerve (r + 1), fun m => (h₀ m).some⟩
            let f : X.rows ⟶ (iteratedBar (r + 1) C).rows := splitBarRowsMap s p (r + 1)
            (∀ n, IsWeakEquivalence (realization.map (f.app n)).hom) ∧
            IsWeakEquivalence (bisimplicialRealization.map (Functor.uncurry.map f)).hom ∧
            IsWeakEquivalence (ReducedBarSpec.realizeMap (ReducedBarSpec.realizedRowsMap f)).hom

/-- Based omega spectra with the adjoints of their structure maps specified. -/
structure OmegaSpectrum where
  space : ℕ → TopCat.{u}
  point : ∀ r, space r
  adjoint : ∀ r, BasedMap (point r) (loopBasepoint (point (r + 1)))
  adjointWeak : ∀ r, IsWeakEquivalence (adjoint r).map

/-- A map commutes with the structure maps. -/
structure OmegaSpectrum.Hom (X Y : OmegaSpectrum.{u}) where
  level : ∀ r, BasedMap (X.point r) (Y.point r)
  commutes : ∀ r (x : X.space r),
    (loopMap (level (r + 1))).map ((X.adjoint r).map x) = (Y.adjoint r).map ((level r).map x)

omit M in
private theorem basedMap_eq_of_map_eq {X Y : TopCat.{u}} {x : X} {y : Y}
    {f g : BasedMap x y} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

omit M in
/-- Two compatible spectrum maps agree when their level maps agree. -/
theorem OmegaSpectrum.Hom.ext_level {X Y : OmegaSpectrum.{u}} {f g : X.Hom Y}
    (h : ∀ r, (f.level r).map = (g.level r).map) : f = g := by
  have h' : f.level = g.level := funext fun r => basedMap_eq_of_map_eq (h r)
  cases f
  cases g
  cases h'
  rfl

instance : Category.{u} OmegaSpectrum.{u} where
  Hom := OmegaSpectrum.Hom
  id X := ⟨fun r => P202Specs.Topology.PointedMap.id (X.point r), fun r x => by
    ext t
    rfl⟩
  comp {X Y Z} f g :=
    ⟨fun r => (g.level r).comp (f.level r), fun r x => by
      apply Path.ext
      funext t
      have hf := congrArg (fun p : Loops (Y.point (r + 1)) => p t) (f.commutes r x)
      have hg := congrArg (fun p : Loops (Z.point (r + 1)) => p t)
        (g.commutes r ((f.level r).map x))
      exact (congrArg (g.level (r + 1)).map hf).trans hg⟩
  id_comp _ := OmegaSpectrum.Hom.ext_level (fun _ => ContinuousMap.comp_id _)
  comp_id _ := OmegaSpectrum.Hom.ext_level (fun _ => ContinuousMap.id_comp _)
  assoc _ _ _ := OmegaSpectrum.Hom.ext_level (fun _ => (ContinuousMap.comp_assoc _ _ _).symm)

/-- Levelwise equivalences in the category of omega spectra. -/
def spectrumWeakEquivalences : MorphismProperty OmegaSpectrum.{u} :=
  fun _ _ f => ∀ r, IsWeakEquivalence (f.level r).map

/-- The adjoints on the actual iterated realizations, with the based bar
comparison and strictly natural structure squares. -/
structure WaldhausenSpectrumStructure where
  adjoint : ∀ (C : WaldhausenCat.{u}) (r : ℕ),
    BasedMap (spectrumBasepoint C r) (loopBasepoint (spectrumBasepoint C (r + 1)))
  weak : ∀ C r, IsWeakEquivalence (adjoint C r).map
  natural : ∀ {C D : WaldhausenCat.{u}} (f : C ⟶ D) r (x : spectrumSpace C r),
    (loopMap (spectrumMap f (r + 1))).map ((adjoint C r).map x) =
      (adjoint D r).map ((spectrumMap f r).map x)
  zero : ∀ C, (adjoint C 0).map = ContinuousMap.id (KSpace C.waldhausen)
  bar : ∀ r : ℕ, BarComparison.{u} r
  barAdjoint : ∀ C (r : ℕ) (x : (realizedBar (r + 1) C).space.obj (op ⦋1⦌)),
    (adjoint C (r + 1)).map (realizedOneEvaluation (r + 1) C x) =
      (loopMap (⟨(bar (r + 1)).homeo C, (bar (r + 1)).based C⟩ :
        BasedMap (ReducedBarSpec.basepoint (realizedBar (r + 1) C))
          (iteratedBasepoint (r + 2) C))).map (ReducedBarSpec.completionUnit (realizedBar (r + 1) C) x)

def waldhausenSpectrum (A : WaldhausenSpectrumStructure.{u}) (C : WaldhausenCat.{u}) :
    OmegaSpectrum.{u} :=
  ⟨spectrumSpace C, spectrumBasepoint C, A.adjoint C, A.weak C⟩

def waldhausenSpectrumMap (A : WaldhausenSpectrumStructure.{u}) {C D : WaldhausenCat.{u}}
    (f : C ⟶ D) : waldhausenSpectrum A C ⟶ waldhausenSpectrum A D :=
  ⟨spectrumMap f, A.natural f⟩

/-- The map induced by an ordinary exact functor in the localization of the
actual omega spectra at levelwise weak equivalences. -/
def stableMap (A : WaldhausenSpectrumStructure.{u}) {C D : WaldhausenCat.{u}}
    (F : C.carrier ⥤ D.carrier) (hF : Exact C.waldhausen D.waldhausen F) :=
  spectrumWeakEquivalences.Q.map (waldhausenSpectrumMap A (normalizedExact F hF))

/-- The actual pointwise coproduct, expressed as the middle of the binary
split flag of the two functors. -/
def sumFunctors {C D : WaldhausenCat.{u}} (F G : C.carrier ⥤ D.carrier) : C.carrier ⥤ D.carrier :=
  (Functor.pi' fun i : Fin 2 => if i = 0 then F else G) ⋙ splitFlagModel D.waldhausen 2 ⋙
    RelativeCofibrationSpec.middle D.waldhausen

/-- The exact functor laws, split inverses and functor additivity hold as
equalities in one localization of compatible spectrum maps. -/
def StableSpectrumLaws (A : WaldhausenSpectrumStructure.{u}) : Prop :=
    (∀ (C : WaldhausenCat.{u}),
      stableMap A (C := C) (D := C) (𝟭 C.carrier) (identityExact C.waldhausen) = 𝟙 _) ∧
    (∀ {C D E : WaldhausenCat.{u}} (F : C.carrier ⥤ D.carrier) (G : D.carrier ⥤ E.carrier)
      (hF : Exact C.waldhausen D.waldhausen F) (hG : Exact D.waldhausen E.waldhausen G),
      stableMap A (C := C) (D := E) (F ⋙ G) (SConstructionSpec.exactComposite hF hG) =
        stableMap A (C := C) (D := D) F hF ≫ stableMap A (C := D) (D := E) G hG) ∧
    (∀ {C D : WaldhausenCat.{u}} (F G : C.carrier ⥤ D.carrier)
      (hF : Exact C.waldhausen D.waldhausen F) (hG : Exact C.waldhausen D.waldhausen G),
      (F ≅ G) → stableMap A (C := C) (D := D) F hF = stableMap A (C := C) (D := D) G hG) ∧
    (∀ (C : WaldhausenCat.{u}) (n : ℕ),
      ∃ (hQ : Exact ((sLevel n).obj C).waldhausen (family C n).waldhausen
            (FlagAdditivitySpec.successiveQuotients C.waldhausen n))
        (hS : Exact (family C n).waldhausen ((sLevel n).obj C).waldhausen
            (splitFlagModel C.waldhausen n)),
        let q := stableMap A (C := (sLevel n).obj C) (D := family C n)
          (FlagAdditivitySpec.successiveQuotients C.waldhausen n) hQ
        let s := stableMap A (C := family C n) (D := (sLevel n).obj C) (splitFlagModel C.waldhausen n) hS
        q ≫ s = 𝟙 _ ∧ s ≫ q = 𝟙 _) ∧
    (∀ {C D : WaldhausenCat.{u}}
      {F₁ F₂ F₃ : _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor C.waldhausen D.waldhausen}
      (i : F₁.val ⟶ F₂.val) (p : F₂.val ⟶ F₃.val),
      _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence
        C.waldhausen D.waldhausen i p →
      ∃ hS : Exact C.waldhausen D.waldhausen (sumFunctors (C := C) (D := D) F₁.val F₃.val),
        stableMap A (C := C) (D := D) F₂.val F₂.property =
          stableMap A (C := C) (D := D) (sumFunctors (C := C) (D := D) F₁.val F₃.val) hS)

def StableSpectrumFunctoriality : Prop :=
  ∃ A : WaldhausenSpectrumStructure.{u}, StableSpectrumLaws A

/-- The model can be built from the relative flags and interval coproducts.
The same flags are used in the split bar, the structure maps and the spectrum laws. -/
def ConnectiveSpectrumConstruction : Prop :=
  ∃ M : RelativeSModels.{u},
    @IteratedIntervalOperators M ∧ @CoherentSplitFlags M ∧ @IteratedSplitComparison M ∧
    @IteratedBarDelooping M ∧ @ConnectiveSpectrum M ∧ @NormalizedSpectrumFunctoriality M ∧
    @StrictSplitBarComparison M ∧ @StableSpectrumFunctoriality M

end KTheoryFoundations.Waldhausen.ConnectiveSpectrumSpec

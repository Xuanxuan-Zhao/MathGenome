import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.BoundedComplexHomotopy
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.FlagAdditivity
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FilteredNerves
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Order.ULift


open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject Topology unitInterval

universe u v u' v'

namespace KTheoryFoundations.BoundedComplexes

open Waldhausen.ConnectiveSpectrumSpec

noncomputable section

/-- The relative cofibration structure records the prescribed classes and zero,
so different witnesses to the existence of the relative models have the same
iterated nerve. -/
theorem iteratedNerve_eq_of_relativeModels (M M' : RelativeSModels.{u}) (r : ℕ) :
    @iteratedNerve.{u} M r = @iteratedNerve.{u} M' r := by
  rfl

/-- The projection from each level to the homotopy category is independent of
the witness used to construct the iterated relative S-models. -/
theorem spectrumSpace_eq_of_relativeModels (M M' : RelativeSModels.{u})
    (C : WaldhausenCat.{u}) (r : ℕ) :
    @spectrumSpace.{u} M C r = @spectrumSpace.{u} M' C r := by
  rfl

section HomotopyGroups

open TopologyModelSpec

/-- The based homotopy group of a chosen level of an omega spectrum. -/
private def spectrumHomotopyGroup (r n : ℕ) : OmegaSpectrum.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of (PiSucc n (X.point r))
  map f := GrpCat.ofHom (piSuccMap n (f.level r))
  map_id X := by
    ext x
    refine Quotient.inductionOn x fun g => ?_
    change Quotient.mk _ (P202Specs.Topology.cubeMap ((𝟙 X : X ⟶ X).level r) g) =
      Quotient.mk _ g
    congr 1
  map_comp f g := by
    ext x
    refine Quotient.inductionOn x fun p => ?_
    change Quotient.mk _ (P202Specs.Topology.cubeMap ((f ≫ g).level r) p) =
      Quotient.mk _ (P202Specs.Topology.cubeMap (g.level r)
        (P202Specs.Topology.cubeMap (f.level r) p))
    congr 1

private theorem spectrumHomotopyGroup_inverts (r n : ℕ) :
    spectrumWeakEquivalences.IsInvertedBy (spectrumHomotopyGroup.{u} r n) := by
  intro X Y f hf
  have hb {Z T : TopCat.{u}} {x : Z} {y : T}
      (g : BasedMap x y) (h : IsWeakEquivalence g.map) :
      Function.Bijective (piSuccMap n g) := by
    obtain ⟨g, rfl⟩ := g
    exact h.2 n x
  exact (ConcreteCategory.isIso_iff_bijective _).2 (hb (f.level r) (hf r))

/-- Homotopy groups send stable map relations in the specified localization to
relations between the actual induced group homomorphisms at each level. -/
private def stableHomotopyGroup (r n : ℕ) :
    spectrumWeakEquivalences.Localization ⥤ GrpCat.{u} :=
  Localization.Construction.lift (spectrumHomotopyGroup r n)
    (spectrumHomotopyGroup_inverts r n)

@[simp] private theorem stableHomotopyGroup_fac (r n : ℕ) :
    spectrumWeakEquivalences.Q ⋙ stableHomotopyGroup.{u} r n = spectrumHomotopyGroup r n :=
  Localization.Construction.fac _ _


private def pointedPiProjection {L : Type*} {X : L → Type u} [∀ l, TopologicalSpace (X l)]
    (x : ∀ l, X l) (j : L) : BasedMap x (x j) :=
  ⟨⟨fun z => z j, continuous_apply j⟩, rfl⟩

/-- Cubes and their relative homotopies in a product are computed coordinatewise. -/
private theorem piSucc_projections_bijective {L : Type*} {X : L → Type u}
    [∀ l, TopologicalSpace (X l)] (x : ∀ l, X l) (n : ℕ) :
    Function.Bijective (fun z : PiSucc n x =>
      fun j => piSuccMap n (pointedPiProjection x j) z) := by
  classical
  refine ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b (fun p q hpq => ?_)
    have hh (j : L) : GenLoop.Homotopic
        (P202Specs.Topology.cubeMap (pointedPiProjection x j) p)
        (P202Specs.Topology.cubeMap (pointedPiProjection x j) q) :=
      Quotient.exact (congrFun hpq j)
    let H j := (hh j).some
    apply Quotient.sound
    refine ⟨⟨{
      toFun := fun t j => H j t
      continuous_toFun := continuous_pi (fun j => (H j).toHomotopy.continuous)
      map_zero_left := fun t => funext fun j => (H j).apply_zero t
      map_one_left := fun t => funext fun j => (H j).apply_one t
    }, ?_⟩⟩
    intro t s hs
    funext j
    exact (H j).prop t s hs
  · intro a
    choose qs hq using fun j => Quotient.exists_rep (a j)
    let p : P202Specs.Topology.CubeMap (n + 1) x :=
      ⟨ContinuousMap.pi (fun j => (qs j).val),
        fun t ht => funext fun j => GenLoop.boundary (qs j) t ht⟩
    refine ⟨Quotient.mk _ p, funext fun j => ?_⟩
    exact hq j

private theorem piSuccMap_bijective_of_weak {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {x : X} {y : Y} (f : BasedMap x y)
    (hf : IsWeakEquivalence f.map) (n : ℕ) :
    Function.Bijective (piSuccMap n f) := by
  obtain ⟨f, rfl⟩ := f
  exact hf.2 n x


open private piSuccMap_comp piSuccMap_congr_map
  from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.BoundedComplexHomotopy

/-- A weak comparison with a finite product gives the product decomposition
on based homotopy groups by the actual coordinate homomorphisms. -/
private theorem piSucc_productComparison_bijective {L : Type*} {T : Type u}
    [TopologicalSpace T] {X : L → Type u} [∀ j, TopologicalSpace (X j)]
    {t : T} {x : ∀ j, X j} (p : ∀ j, BasedMap t (x j)) (n : ℕ)
    (hp : IsWeakEquivalence (ContinuousMap.pi fun j => (p j).map)) :
    Function.Bijective (fun a : PiSucc n t => fun j => piSuccMap n (p j) a) := by
  let f : BasedMap t x := ⟨ContinuousMap.pi fun j => (p j).map, funext fun j => (p j).point⟩
  have hf := piSuccMap_bijective_of_weak f hp n
  have hg := piSucc_projections_bijective x n
  have he (j : L) : piSuccMap n (p j) =
      (piSuccMap n (pointedPiProjection x j)).comp (piSuccMap n f) :=
    (piSuccMap_congr_map (by rfl) n).trans (piSuccMap_comp f (pointedPiProjection x j) n)
  convert hg.comp hf using 1
  funext a j
  exact DFunLike.congr_fun (he j) a

end HomotopyGroups


section PositiveGroups

open TopologyModelSpec Waldhausen
open private identityExact from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum

variable [RelativeSModels.{u}]

/-- The actual based homotopy group functor on positive iterated realizations. -/
def positiveHomotopyGroup (r n : ℕ) : WaldhausenCat.{u} ⥤ GrpCat.{u} :=
  Specs.C10BoundedHomotopy.positiveHomotopyGroup r n

private theorem stableHomotopyGroup_map_strict (S : WaldhausenSpectrumStructure.{u})
    {C D : WaldhausenCat.{u}} (f : C ⟶ D) (r n : ℕ) :
    (stableHomotopyGroup (r + 1) n).map (spectrumWeakEquivalences.Q.map (waldhausenSpectrumMap S f)) =
      (positiveHomotopyGroup r n).map f := by
  have h := CategoryTheory.Functor.congr_hom
    (stableHomotopyGroup_fac (r + 1) n) (waldhausenSpectrumMap S f)
  change (stableHomotopyGroup (r + 1) n).map
    (spectrumWeakEquivalences.Q.map (waldhausenSpectrumMap S f)) =
      𝟙 _ ≫ (positiveHomotopyGroup r n).map f ≫ 𝟙 _ at h
  simpa only [Category.id_comp, Category.comp_id] using h

theorem positiveHomotopyGroup_map_normalized (S : WaldhausenSpectrumStructure.{u})
    (laws : StableSpectrumLaws S) {C D : WaldhausenCat.{u}}
    (f : C ⟶ D) (r n : ℕ) :
    (positiveHomotopyGroup r n).map (normalizedExact f.functor f.exactness) =
      (positiveHomotopyGroup r n).map f := by
  let N := normalizedExact (C := D) (D := D) (𝟭 D.carrier) (identityExact D.waldhausen)
  have hN : (positiveHomotopyGroup r n).map N = 𝟙 _ := by
    have h := congrArg (fun g => (stableHomotopyGroup (r + 1) n).map g) (laws.1 D)
    change (stableHomotopyGroup (r + 1) n).map
      (spectrumWeakEquivalences.Q.map (waldhausenSpectrumMap S N)) = _ at h
    rw [stableHomotopyGroup_map_strict] at h
    exact h.trans ((stableHomotopyGroup (r + 1) n).map_id _)
  have eq : normalizedExact f.functor f.exactness = f ≫ N := StrictExact.ext_functor rfl
  rw [eq, Functor.map_comp, hN, Category.comp_id]

/-- The family product in the term comparison induces a bijection on the
actual homotopy groups by the projection maps. -/
private theorem familyProjections_bijective (S : WaldhausenSpectrumStructure.{u})
    (C : WaldhausenCat.{u}) (m r n : ℕ) (hprod : Specs.C10Terms.SpectrumFamilyProduct S C m) :
    ∃ hp : ∀ k : Fin m, Waldhausen.IsExact (family C m).waldhausen C.waldhausen
      (FlagAdditivitySpec.familyProjection C.carrier k),
      Function.Bijective (fun a : PiSucc n (iteratedBasepoint (r + 1) (family C m)) =>
        fun k => (positiveHomotopyGroup r n).map (Specs.C10Terms.strictFamilyProjection C k (hp k)) a) := by
  obtain ⟨hp, h⟩ := hprod
  refine ⟨hp, ?_⟩
  exact piSucc_productComparison_bijective
    (fun k => iteratedBasedMap (r + 1) (Specs.C10Terms.strictFamilyProjection C k (hp k))) n (h (r + 1))

end PositiveGroups


abbrev groupMap [RelativeSModels.{u}] (r n : ℕ) {C D : WaldhausenCat.{u}}
    (F : C.carrier ⥤ D.carrier) (hF : Waldhausen.IsExact C.waldhausen D.waldhausen F) :=
  (positiveHomotopyGroup r n).map (normalizedExact F hF)

private theorem stableHomotopyGroup_map [RelativeSModels.{u}]
    (S : WaldhausenSpectrumStructure.{u}) {C D : WaldhausenCat.{u}}
    (F : C.carrier ⥤ D.carrier) (hF : Waldhausen.IsExact C.waldhausen D.waldhausen F) (r n : ℕ) :
    (stableHomotopyGroup (r + 1) n).map (stableMap S (C := C) (D := D) F hF) =
      groupMap r n F hF :=
  stableHomotopyGroup_map_strict S _ r n

section InducedGroupLaws

open Waldhausen
open private identityExact from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum

variable [RelativeSModels.{u}] (S : WaldhausenSpectrumStructure.{u}) (hS : StableSpectrumLaws S)
  (r n : ℕ)

include hS in
private theorem groupMap_id (C : WaldhausenCat.{u}) :
    groupMap r n (C := C) (D := C) (𝟭 C.carrier) (identityExact C.waldhausen) = 𝟙 _ := by
  let Φ := stableHomotopyGroup (r + 1) n
  exact (stableHomotopyGroup_map S (C := C) (D := C) _ _ r n).symm.trans
    ((congrArg (fun z => Φ.map z) (hS.1 C)).trans (Φ.map_id _))

include hS in
theorem groupMap_comp {C D T : WaldhausenCat.{u}} (F : C.carrier ⥤ D.carrier)
    (G : D.carrier ⥤ T.carrier) (hF : IsExact C.waldhausen D.waldhausen F)
    (hG : IsExact D.waldhausen T.waldhausen G) :
    groupMap r n (C := C) (D := T) (F ⋙ G) (SConstructionSpec.exactComposite hF hG) =
      groupMap r n (C := C) (D := D) F hF ≫ groupMap r n (C := D) (D := T) G hG := by
  let Φ := stableHomotopyGroup (r + 1) n
  have h := congrArg (fun z => Φ.map z) (@hS.2.1 C D T F G hF hG)
  rw [Φ.map_comp] at h
  exact (stableHomotopyGroup_map S _ _ r n).symm.trans
    (h.trans (congrArg₂ (· ≫ ·) (stableHomotopyGroup_map S _ _ r n)
      (stableHomotopyGroup_map S _ _ r n)))

include hS in
private theorem groupMap_iso {C D : WaldhausenCat.{u}} {F G : C.carrier ⥤ D.carrier}
    (hF : IsExact C.waldhausen D.waldhausen F) (hG : IsExact C.waldhausen D.waldhausen G)
    (e : F ≅ G) :
    groupMap r n (C := C) (D := D) F hF = groupMap r n (C := C) (D := D) G hG := by
  let Φ := stableHomotopyGroup (r + 1) n
  have h := congrArg (fun z => Φ.map z) (@hS.2.2.1 C D F G hF hG e)
  exact (stableHomotopyGroup_map S _ _ r n).symm.trans
    (h.trans (stableHomotopyGroup_map S _ _ r n))

private theorem groupMap_inverse {C D : WaldhausenCat.{u}} (F : C.carrier ⥤ D.carrier)
    (G : D.carrier ⥤ C.carrier) (hF : IsExact C.waldhausen D.waldhausen F)
    (hG : IsExact D.waldhausen C.waldhausen G)
    (hFG : stableMap S (C := C) (D := D) F hF ≫ stableMap S (C := D) (D := C) G hG = 𝟙 _)
    (hGF : stableMap S (C := D) (D := C) G hG ≫ stableMap S (C := C) (D := D) F hF = 𝟙 _) :
    Function.Bijective (groupMap r n (C := C) (D := D) F hF) := by
  let Φ := stableHomotopyGroup (r + 1) n
  have h₁ := (Φ.map_comp _ _).symm.trans
    ((congrArg (fun z => Φ.map z) hFG).trans (Φ.map_id _))
  have h₂ := (Φ.map_comp _ _).symm.trans
    ((congrArg (fun z => Φ.map z) hGF).trans (Φ.map_id _))
  dsimp only [Φ] at h₁ h₂
  rw [stableHomotopyGroup_map, stableHomotopyGroup_map] at h₁ h₂
  exact ⟨Function.LeftInverse.injective (fun a => ConcreteCategory.congr_hom h₁ a),
    Function.RightInverse.surjective (fun a => ConcreteCategory.congr_hom h₂ a)⟩

end InducedGroupLaws


section ZeroMaps

open TopologyModelSpec Waldhausen
open private iteratedNerve_trivial from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum
open private realizationMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def constantZero {C D : WaldhausenCat.{u}} : C ⟶ D where
  functor := (Functor.const C.carrier).obj D.waldhausen.zero
  exactness := ⟨D.waldhausen.zeroIsZero, fun {_ _} _ _ => D.waldhausen.cofibrations.id_mem _,
    fun {_ _} _ _ => D.waldhausen.weakEquivalences.id_mem _,
    fun {_ _ _ _ _ _ _ _} _ _ => IsPushout.of_id_fst⟩
  zero := rfl

variable [M : RelativeSModels.{u}]

private theorem iteratedRealization_subsingleton (C : WaldhausenCat.{u})
    (h : ∀ X : C.carrier, X = C.waldhausen.zero) (r : ℕ) :
    Subsingleton ((iteratedRealization r).obj C) := by
  let X := (iteratedNerve r).obj C
  let a := chosenVertex r C
  have he : (𝟙 X : X ⟶ X) = SSet.const a := by
    ext m : 1
    apply ConcreteCategory.hom_ext
    intro p
    exact (iteratedNerve_trivial r C h m).elim _ _
  have ev (z : realization.obj X) : z = vertex a := by
    have eq := congrArg (fun f : X ⟶ X => realization.map f z) he
    rw [realization.map_id] at eq
    exact eq.trans (realizationMap_const a z)
  exact ⟨fun y z => (ev y).trans (ev z).symm⟩

private theorem zero_groupMap_strict {C D : WaldhausenCat.{u}} (r n : ℕ)
    (a : (positiveHomotopyGroup r n).obj C) :
    (positiveHomotopyGroup r n).map (constantZero : C ⟶ D) a = 1 := by
  let T := (sLevel 0).obj D
  let e : T ⟶ D := intervalEvaluation D (SConstructionSpec.diagonal (0 : Fin 1))
  have ht : Subsingleton ((iteratedRealization (r + 1)).obj T) :=
    iteratedRealization_subsingleton T (M.zeroUnique D.waldhausen) (r + 1)
  have hg : Subsingleton ((positiveHomotopyGroup r n).obj T) := by
    constructor
    intro a b
    refine Quotient.inductionOn₂ a b fun p q => ?_
    congr 1
    exact Subtype.ext (ContinuousMap.ext fun _ => ht.elim _ _)
  have comp : (constantZero : C ⟶ T) ≫ e = (constantZero : C ⟶ D) := by
    apply StrictExact.ext_functor
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro X Y f
    change e.functor.map (𝟙 T.waldhausen.zero) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    exact (e.functor.map_id _).trans ((Category.id_comp _).symm.trans (Category.id_comp _).symm)

  have h1 : (positiveHomotopyGroup r n).map (constantZero : C ⟶ T) a = 1 := hg.elim _ _
  have hcomp := (positiveHomotopyGroup r n).map_comp (constantZero : C ⟶ T) e
  rw [comp] at hcomp
  exact (ConcreteCategory.congr_hom hcomp a).trans
    ((congrArg (fun z => (positiveHomotopyGroup r n).map e z) h1).trans (map_one _))

end ZeroMaps


section SumMaps

open Waldhausen
open FlagAdditivitySpec (familyProjection)
open RelativeCofibrationSpec (pointwiseFamily middle)
open private family_pushout from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations
open private includeFamily includeFamily_eval includeFamily_exact includeFamily_zero splitMiddle_unitIso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.FlagAdditivity
open private identityExact from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum

variable [M : RelativeSModels.{u}]

private theorem isPointwiseFamily (C : WaldhausenCat.{u}) (m : ℕ) :
    pointwiseFamily C.waldhausen m (family C m).waldhausen :=
  ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

private theorem piFunctor_exact {C D : WaldhausenCat.{u}} {m : ℕ}
    (F : Fin m → C.carrier ⥤ D.carrier) (hF : ∀ j, IsExact C.waldhausen D.waldhausen (F j)) :
    IsExact C.waldhausen (family D m).waldhausen (Functor.pi' F) := by
  refine ⟨?_, fun _ _ f hf j => (hF j).2.1 f hf, fun _ _ f hf j => (hF j).2.2.1 f hf, ?_⟩
  · let e : (Functor.pi' F).obj C.waldhausen.zero ≅ (family D m).waldhausen.zero :=
      Pi.isoMk fun j => (hF j).1.iso D.waldhausen.zeroIsZero
    exact (family D m).waldhausen.zeroIsZero.of_iso e
  · intro A B X P j g l k hj h
    exact family_pushout (fun t => (hF t).2.2.2 hj h)

omit M in
private theorem waldhausenStructure_eq {C : Type u} [Category.{u} C]
    {W V : WaldhausenStructure C} (hz : W.zero = V.zero)
    (hc : W.cofibrations = V.cofibrations) (hv : W.weakEquivalences = V.weakEquivalences) :
    W = V := by
  cases W
  cases V
  cases hz
  cases hc
  cases hv
  rfl

private theorem splitMiddle_exact (C : WaldhausenCat.{u}) :
    IsExact (family C 2).waldhausen C.waldhausen
      (splitFlagModel C.waldhausen 2 ⋙ middle C.waldhausen) := by
  let F := M.flags C.waldhausen 2
  have e₁ : F.family = (family C 2).waldhausen := by
    apply waldhausenStructure_eq F.isPointwise.1
    · funext X Y f
      exact propext (F.isPointwise.2.1 X Y f)
    · funext X Y f
      exact propext (F.isPointwise.2.2 X Y f)
  have e₂ : F.relative = (sLevel 2 |>.obj C).waldhausen :=
    waldhausenStructure_eq F.isRelative.1 F.isRelative.2.1 F.isRelative.2.2
  have hF : IsExact (family C 2).waldhausen ((sLevel 2).obj C).waldhausen F.split :=
    e₁ ▸ e₂ ▸ F.splitExact
  exact SConstructionSpec.exactComposite hF
    (intervalEvaluation C (SConstructionSpec.row (2 : Fin 3))).exactness

private theorem sumFunctors_exact {C D : WaldhausenCat.{u}}
    {F G : C.carrier ⥤ D.carrier} (hF : IsExact C.waldhausen D.waldhausen F)
    (hG : IsExact C.waldhausen D.waldhausen G) :
    IsExact C.waldhausen D.waldhausen (sumFunctors (C := C) (D := D) F G) := by
  let H : Fin 2 → C.carrier ⥤ D.carrier := fun j => if j = 0 then F else G
  have hH (j : Fin 2) : IsExact C.waldhausen D.waldhausen (H j) := by
    unfold H
    split <;> assumption
  exact SConstructionSpec.exactComposite
    (piFunctor_exact (C := C) (D := D) H hH) (splitMiddle_exact D)

private def familyInclusion (C : WaldhausenCat.{u}) {m : ℕ} (k : Fin m) : C ⟶ family C m :=
  ⟨includeFamily C.waldhausen k,
    includeFamily_exact C.waldhausen _ (isPointwiseFamily C m) k,
    includeFamily_zero C.waldhausen _ (isPointwiseFamily C m) k⟩

private theorem familyInclusion_proj (C : WaldhausenCat.{u}) {m : ℕ} (k j : Fin m)
    (hp : IsExact (family C m).waldhausen C.waldhausen (familyProjection C.carrier j)) :
    familyInclusion C k ≫ Specs.C10Terms.strictFamilyProjection C j hp =
      if j = k then 𝟙 C else constantZero := by
  split_ifs with h
  · exact StrictExact.ext_functor ((includeFamily_eval C.waldhausen k j).trans (ite_eq_left h))
  · exact StrictExact.ext_functor ((includeFamily_eval C.waldhausen k j).trans (ite_eq_right h))

/-- On the positive homotopy groups the map of the pointwise split sum is the
product of the two maps. This is the sum in additive notation. -/
private theorem sumFunctors_groupMap (S : WaldhausenSpectrumStructure.{u})
    (laws : StableSpectrumLaws S) {C D : WaldhausenCat.{u}}
    (hprod : Specs.C10Terms.SpectrumFamilyProduct S D 2)
    {F G : C.carrier ⥤ D.carrier} (hF : IsExact C.waldhausen D.waldhausen F)
    (hG : IsExact C.waldhausen D.waldhausen G) (r n : ℕ)
    (x : (positiveHomotopyGroup r n).obj C) :
    groupMap r n (C := C) (D := D) (sumFunctors (C := C) (D := D) F G)
      (sumFunctors_exact hF hG) x =
      groupMap r n (C := C) (D := D) F hF x * groupMap r n (C := C) (D := D) G hG x := by
  let P := family D 2
  let H (j : Fin 2) := if j = 0 then F else G
  have hH (j : Fin 2) : IsExact C.waldhausen D.waldhausen (H j) := by
    unfold H
    split <;> assumption
  let T := Functor.pi' H
  let B := splitFlagModel D.waldhausen 2 ⋙ middle D.waldhausen
  let hT := piFunctor_exact H hH
  let hB := splitMiddle_exact D
  let Gₚ := positiveHomotopyGroup r n
  obtain ⟨hp, hb⟩ := familyProjections_bijective S D 2 r n hprod
  let proj (j : Fin 2) := Specs.C10Terms.strictFamilyProjection D j (hp j)
  let ins (j : Fin 2) := familyInclusion D j
  have hcoord (j : Fin 2) : Gₚ.map (proj j) (groupMap r n (C := C) (D := P) T hT x) =
      groupMap r n (C := C) (D := D) (H j) (hH j) x := by
    have hh := groupMap_comp S laws r n (C := C) (D := P) (T := D) T
      (proj j).functor hT (hp j)
    have ee := positiveHomotopyGroup_map_normalized S laws (proj j) r n
    exact (ConcreteCategory.congr_hom
      (hh.trans (congrArg (fun p => groupMap r n (C := C) (D := P) T hT ≫ p) ee)) x).symm
  have hi (k j : Fin 2) (y : Gₚ.obj D) :
      Gₚ.map (proj j) (Gₚ.map (ins k) y) = if j = k then y else 1 := by
    have p := Gₚ.map_comp (ins k) (proj j)
    rw [familyInclusion_proj] at p
    by_cases hj : j = k
    · rw [ite_eq_left hj, Gₚ.map_id] at p
      simpa [hj] using (ConcreteCategory.congr_hom p y).symm
    · rw [ite_eq_right hj] at p
      exact (ConcreteCategory.congr_hom p y).symm.trans
        ((zero_groupMap_strict r n y).trans (ite_eq_right hj).symm)
  have hu (j : Fin 2) (y : Gₚ.obj D) :
      groupMap r n (C := P) (D := D) B hB (Gₚ.map (ins j) y) = y := by
    have hunit := groupMap_iso S laws r n (C := D) (D := D) (identityExact D.waldhausen)
      (SConstructionSpec.exactComposite (ins j).exactness hB)
      (splitMiddle_unitIso D.waldhausen (M.flags D.waldhausen 2).splitData j)
    have hcomp := groupMap_comp S laws r n (ins j).functor B (ins j).exactness hB
    have ee := positiveHomotopyGroup_map_normalized S laws (ins j) r n
    have hcomp' := hcomp.trans (congrArg (fun p => p ≫ groupMap r n (C := P) (D := D) B hB) ee)
    exact (ConcreteCategory.congr_hom (hcomp'.symm.trans (hunit.symm.trans
      (groupMap_id S laws r n D))) y)
  let y₀ := groupMap r n (C := C) (D := D) F hF x
  let y₁ := groupMap r n (C := C) (D := D) G hG x
  have hpair : groupMap r n (C := C) (D := P) T hT x =
      Gₚ.map (ins 0) y₀ * Gₚ.map (ins 1) y₁ := by
    apply hb.1
    funext j
    change Gₚ.map (proj j) _ = Gₚ.map (proj j) _
    rw [map_mul, hi, hi, hcoord]
    fin_cases j
    · simp [H, y₀]
    · simp [H, y₁]
  have h := ConcreteCategory.congr_hom
    (groupMap_comp S laws r n (C := C) (D := P) (T := D) T B hT hB) x
  exact h.trans (by
    change groupMap r n (C := P) (D := D) B hB (groupMap r n (C := C) (D := P) T hT x) = _
    rw [hpair, map_mul, hu, hu])


/-- A comparison with the family category by pointwise evaluations induces a
bijection onto the product by those same evaluations. -/
private theorem groupMap_family_bijective
    (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K)
    {C D : WaldhausenCat.{u}} {m : ℕ}
    (F : Fin m → C.carrier ⥤ D.carrier)
    (hF : IsExact C.waldhausen (family D m).waldhausen (Functor.pi' F))
    (hprod : Specs.C10Terms.SpectrumFamilyProduct K D m) (r n : ℕ)
    (hbij : Function.Bijective (groupMap r n (C := C) (D := family D m) (Functor.pi' F) hF)) :
    ∃ hp : ∀ j, IsExact C.waldhausen D.waldhausen (F j),
      Function.Bijective (fun x : (positiveHomotopyGroup r n).obj C =>
        fun j => groupMap r n (C := C) (D := D) (F j) (hp j) x) := by
  obtain ⟨hp, hproj⟩ := familyProjections_bijective K D m r n hprod
  let p j := Specs.C10Terms.strictFamilyProjection D j (hp j)
  let hcomp (j : Fin m) : IsExact C.waldhausen D.waldhausen (F j) :=
    SConstructionSpec.exactComposite hF (hp j)
  have hj (j : Fin m) :
      groupMap r n (C := C) (D := D) (F j) (hcomp j) =
        groupMap r n (C := C) (D := family D m) (Functor.pi' F) hF ≫
        (positiveHomotopyGroup r n).map (p j) :=
    (groupMap_comp K laws r n (C := C) (D := family D m) (T := D)
      (Functor.pi' F) (p j).functor hF (hp j)).trans
      (congrArg (fun e => groupMap r n (C := C) (D := family D m) (Functor.pi' F) hF ≫ e)
        (positiveHomotopyGroup_map_normalized K laws (p j) r n))
  refine ⟨hcomp, ?_⟩
  convert hproj.comp hbij using 1
  funext x j
  exact ConcreteCategory.congr_hom (hj j) x

end SumMaps

section ComplexInclusions

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {i : E ⥤ A} [i.Additive]
  {D : ExactStructureData E} {small big : Option (ℤ × ℤ)} {s t : Bool}

/-- A support inclusion or the forgetful inclusion from acyclic complexes is
Waldhausen exact when it preserves the chosen weak equivalences. -/
private theorem complexInclusion_isExact (h : Embedding D i)
    (H : objects i small s ≤ objects i big t)
    {W : Waldhausen.WaldhausenStructure (Complexes i small s)}
    {V : Waldhausen.WaldhausenStructure (Complexes i big t)}
    (hW : W.cofibrations = cofibrations D) (hV : V.cofibrations = cofibrations D)
    (hv : ∀ ⦃X Y : Complexes i small s⦄ (f : X ⟶ Y), W.weakEquivalences f →
      V.weakEquivalences ((ObjectProperty.ιOfLE H).map f)) :
    Waldhausen.IsExact W V (ObjectProperty.ιOfLE H) := by
  let F := ObjectProperty.ιOfLE H
  have : F.Additive := ⟨by intros; rfl⟩
  let := h.full
  let := h.faithful
  refine ⟨F.map_isZero W.zeroIsZero, ?_, hv, ?_⟩
  · intro X Y f hf
    rw [hW] at hf
    rw [hV]
    exact hf
  · intro X Y Z P f g j k hf sq
    rw [hW] at hf
    have hp := map_pushout h sq hf
    apply IsPushout.of_map_of_faithful (inclusion i big t)
    exact hp

end ComplexInclusions


section FilteredFlags

open Waldhausen
open CategoryTheory.Limits

private structure ExactEmbedding {C D : WaldhausenCat.{u}} (F : C ⟶ D) : Prop where
  full : F.functor.Full
  faithful : F.functor.Faithful
  injective_obj : Function.Injective F.functor.obj
  reflects_cofibration {X Y : C.carrier} (f : X ⟶ Y) :
    D.waldhausen.cofibrations (F.functor.map f) → C.waldhausen.cofibrations f
  reflects_weak {X Y : C.carrier} (f : X ⟶ Y) :
    D.waldhausen.weakEquivalences (F.functor.map f) → C.waldhausen.weakEquivalences f

private theorem whiskerRight_injective_obj
    {J C D : Type*} [Category* J] [Category* C] [Category* D]
    {F : C ⥤ D} [F.Faithful] (hF : Function.Injective F.obj) :
    Function.Injective (fun X : J ⥤ C => X ⋙ F) := by
  intro X Y h
  have e (j : J) : X.obj j = Y.obj j := hF (congrArg (fun T : J ⥤ D => T.obj j) h)
  refine CategoryTheory.Functor.ext e ?_
  intro j k f
  apply F.map_injective
  simpa only [F.map_comp, eqToHom_map, Functor.comp_obj, Functor.comp_map] using
    (CategoryTheory.Functor.congr_hom h f)

private def liftDiagram {J C D : Type*} [Category* J] [Category* C] [Category* D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (X : J ⥤ D)
    (hX : ∀ j, X.obj j ∈ Set.range F.obj) : J ⥤ C where
  obj j := (hX j).choose
  map {j k} f := F.preimage (eqToHom (hX j).choose_spec ≫ X.map f ≫
    eqToHom (hX k).choose_spec.symm)
  map_id j := by apply F.map_injective; simp
  map_comp f g := by apply F.map_injective; simp

private theorem liftDiagram_comp {J C D : Type*} [Category* J] [Category* C] [Category* D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (X : J ⥤ D)
    (hX : ∀ j, X.obj j ∈ Set.range F.obj) :
    liftDiagram F X hX ⋙ F = X := by
  refine CategoryTheory.Functor.ext (fun j => (hX j).choose_spec) ?_
  intros
  exact F.map_preimage _

private theorem isSObject_of_comp
    {C D : WaldhausenCat.{u}} {F : C ⟶ D} (hF : ExactEmbedding F)
    {n : ℕ} (X : SConstructionSpec.Ar n ⥤ C.carrier)
    (hX : SConstructionSpec.IsSObject D.waldhausen (X ⋙ F.functor)) :
    SConstructionSpec.IsSObject C.waldhausen X := by
  let := hF.full
  let := hF.faithful
  refine ⟨fun j => hF.injective_obj ((hX.1 j).trans F.zero.symm),
    fun i j k h l => hF.reflects_cofibration _ (hX.2.1 i j k h l), ?_⟩
  intro i j k h l
  exact (hX.2.2 i j k h l).of_map_of_faithful F.functor

variable [RelativeSModels.{u}]

private theorem sLevel_obj_mem_range
    {C D : WaldhausenCat.{u}} {F : C ⟶ D} (hF : ExactEmbedding F)
    {n : ℕ} (X : ((sLevel n).obj D).carrier)
    (hX : ∀ j, X.obj.obj j ∈ Set.range F.functor.obj) :
    X ∈ Set.range ((sLevel n).map F).functor.obj := by
  let := hF.full
  let := hF.faithful
  let T := liftDiagram F.functor X.obj hX
  have hT : T ⋙ F.functor = X.obj := liftDiagram_comp _ _ _
  refine ⟨⟨T, isSObject_of_comp hF T (hT.symm ▸ X.property)⟩, ?_⟩
  exact ObjectProperty.FullSubcategory.ext hT

private theorem exactEmbedding_sLevel {C D : WaldhausenCat.{u}} {F : C ⟶ D}
    (hF : ExactEmbedding F) (n : ℕ) : ExactEmbedding ((sLevel n).map F) := by
  let := hF.full
  let := hF.faithful
  let f := ((sLevel n).map F).functor
  let FF := Functor.FullyFaithful.ofFullyFaithful F.functor
  let H := FF.whiskeringRight (SConstructionSpec.Ar n)
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_, ?_, ?_⟩
  · intro X Y g
    exact ⟨⟨H.preimage g.hom⟩, ObjectProperty.hom_ext _ (H.map_preimage _)⟩
  · intro X Y g k h
    apply ObjectProperty.hom_ext
    exact H.map_injective (congrArg (fun a : f.obj X ⟶ f.obj Y => a.hom) h)
  · intro X Y h
    apply ObjectProperty.FullSubcategory.ext
    exact whiskerRight_injective_obj hF.injective_obj
      (congrArg ObjectProperty.FullSubcategory.obj h)
  · intro X Y g hg
    change RelativeCofibrationSpec.cofibrations _ _ g
    change RelativeCofibrationSpec.cofibrations _ _ (f.map g) at hg
    refine ⟨fun j => hF.reflects_cofibration _ (hg.1 j), ?_⟩
    intro i j hij
    let Q := RelativeCofibrationSpec.horizontalSquare g (Fin.zero_le i) hij.le
    let Q' := RelativeCofibrationSpec.horizontalSquare (f.map g) (Fin.zero_le i) hij.le
    obtain ⟨P, a, b, hP, hc⟩ := hg.2 i j hij
    let fa := X.obj.map (SConstructionSpec.across (Fin.zero_le i) hij.le)
    let fb := g.hom.app (SConstructionSpec.row i)
    have t : C.waldhausen.cofibrations fa := X.property.2.1 0 i j (Fin.zero_le i) hij.le
    have : HasPushout fa fb := C.waldhausen.hasPushout fa fb t
    let cpp := IsPushout.of_hasPushout fa fb
    have hm := F.exactness.2.2.2 t cpp
    let e := hm.isoIsPushout _ _ hP
    let k := cpp.desc _ _ Q.w
    have hk : F.functor.map k = e.hom ≫ hP.desc _ _ Q'.w := by
      apply hm.hom_ext
      · have hl : pushout.inl fa fb ≫ k = g.hom.app (SConstructionSpec.row j) :=
          cpp.inl_desc _ _ _
        have hr : F.functor.map (pushout.inl fa fb) ≫ e.hom = a :=
          hm.inl_isoIsPushout_hom _ _ hP
        exact (F.functor.map_comp _ _).symm.trans
          ((congrArg F.functor.map hl).trans
            ((hP.inl_desc _ _ _).symm.trans
              ((congrArg (fun z => z ≫ hP.desc _ _ Q'.w) hr).symm.trans (Category.assoc _ _ _))))
      · have hl : pushout.inr fa fb ≫ k = Y.obj.map (SConstructionSpec.across (Fin.zero_le i) hij.le) :=
          cpp.inr_desc _ _ _
        have hr : F.functor.map (pushout.inr fa fb) ≫ e.hom = b :=
          hm.inr_isoIsPushout_hom _ _ hP
        exact (F.functor.map_comp _ _).symm.trans
          ((congrArg F.functor.map hl).trans
            ((hP.inr_desc _ _ _).symm.trans
              ((congrArg (fun z => z ≫ hP.desc _ _ Q'.w) hr).symm.trans (Category.assoc _ _ _))))
    refine ⟨_, _, _, cpp, hF.reflects_cofibration _ ?_⟩
    change D.waldhausen.cofibrations (F.functor.map k)
    rw [hk]
    exact D.waldhausen.cofibrations.comp_mem _ _
      (D.waldhausen.isomorphisms_le_cofibrations _ inferInstance) hc
  · intro X Y g hg j
    exact hF.reflects_weak _ (hg j)


omit [RelativeSModels] in
private theorem exactEmbedding_weakCategory {C D : WaldhausenCat.{u}} {F : C ⟶ D}
    (hF : ExactEmbedding F) :
    let G := (weakCategories.map F).toFunctor
    G.Full ∧ G.Faithful ∧ Function.Injective G.obj := by
  let := hF.full
  let := hF.faithful
  let G := (weakCategories.map F).toFunctor
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_⟩
  · intro X Y g
    let f := F.functor.preimage g.hom
    have hf : F.functor.map f = g.hom := F.functor.map_preimage _
    refine ⟨⟨f, hF.reflects_weak f (hf.symm ▸ g.property)⟩, ?_⟩
    exact WideSubcategory.hom_ext _ hf
  · intro X Y f g h
    apply WideSubcategory.hom_ext
    exact F.functor.map_injective (congrArg (fun k => k.hom) h)
  · intro X Y h
    cases X
    cases Y
    exact congrArg WideSubcategory.mk (hF.injective_obj (congrArg (fun k => k.obj) h))

private theorem iteratedNerve_app_injective {C D : WaldhausenCat.{u}} {F : C ⟶ D}
    (hF : ExactEmbedding F) (r : ℕ) (m : SimplexCategoryᵒᵖ) :
    Function.Injective (((iteratedNerve r).map F).app m) := by
  induction r generalizing C D with
  | zero =>
    let G := (weakCategories.map F).toFunctor
    obtain ⟨_, hfaith, hinj⟩ := exactEmbedding_weakCategory hF
    let : G.Faithful := hfaith
    exact whiskerRight_injective_obj hinj
  | succ r ih =>
    exact ih (exactEmbedding_sLevel hF m.unop.len)

private def CoversFiniteFamilies {J : Type u} [Category.{u} J]
    {F : J ⥤ WaldhausenCat.{u}} (c : Cocone F) : Prop :=
  ∀ {L : Type u} [Finite L] (x : L → c.pt.carrier),
    ∃ j : J, ∀ i, x i ∈ Set.range (c.ι.app j).functor.obj

private theorem coversFiniteFamilies_sLevel {J : Type u} [Category.{u} J]
    {F : J ⥤ WaldhausenCat.{u}} {c : Cocone F}
    (hc : CoversFiniteFamilies c) (hf : ∀ j, ExactEmbedding (c.ι.app j)) (n : ℕ) :
    CoversFiniteFamilies ((sLevel n).mapCocone c) := by
  intro L _ x
  obtain ⟨j, hj⟩ := hc (fun t : L × SConstructionSpec.Ar n => (x t.1).obj.obj t.2)
  exact ⟨j, fun i => sLevel_obj_mem_range (hf j) (x i) (fun k => hj (i, k))⟩

private theorem iteratedNerve_app_surj {J : Type u} [Category.{u} J]
    {F : J ⥤ WaldhausenCat.{u}} {c : Cocone F}
    (hc : CoversFiniteFamilies c) (hf : ∀ j, ExactEmbedding (c.ι.app j))
    (r : ℕ) (m : SimplexCategoryᵒᵖ) (x : ((iteratedNerve r).obj c.pt).obj m) :
    ∃ (j : J) (y : ((iteratedNerve r).obj (F.obj j)).obj m),
      ((iteratedNerve r).map (c.ι.app j)).app m y = x := by
  induction r generalizing F with
  | zero =>
    change (Fin (m.unop.len + 1) ⥤ weakCategory c.pt) at x
    obtain ⟨j, hj⟩ := hc (fun t : ULift.{u} (Fin (m.unop.len + 1)) => (x.obj t.down).obj)
    let G := (weakCategories.map (c.ι.app j)).toFunctor
    obtain ⟨hfull, hfaith, _⟩ := exactEmbedding_weakCategory (hf j)
    let : G.Full := hfull
    let : G.Faithful := hfaith
    have hG (t : Fin (m.unop.len + 1)) : x.obj t ∈ Set.range G.obj := by
      rcases hj (ULift.up t) with ⟨b, hb⟩
      exact ⟨⟨b⟩, congrArg WideSubcategory.mk hb⟩
    exact ⟨j, liftDiagram G x hG, liftDiagram_comp _ _ _⟩
  | succ r ih =>
    exact ih (coversFiniteFamilies_sLevel hc hf m.unop.len)
      (fun j => exactEmbedding_sLevel (hf j) _) x

/-- A filtered union of full Waldhausen subcategories that preserves the
chosen zero and contains every finite family of objects is a degreewise
union on the iterated S-nerve. -/
private def iteratedNerve_isColimit {J : Type u} [Category.{u} J] [IsFiltered J]
    {F : J ⥤ WaldhausenCat.{u}} {c : Cocone F}
    (hc : CoversFiniteFamilies c) (hf : ∀ j, ExactEmbedding (c.ι.app j)) (r : ℕ) :
    IsColimit ((iteratedNerve r).mapCocone c) := by
  apply evaluationJointlyReflectsColimits
  intro m
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro a
    obtain ⟨j, x, e⟩ := iteratedNerve_app_surj hc hf r m a
    exact ⟨j, x, e.symm⟩
  · intro j x y h
    have e : x = y := iteratedNerve_app_injective (hf j) r m h
    exact ⟨j, 𝟙 j, by rw [e]⟩

end FilteredFlags

section Euler

variable (G : Type*) [AddCommGroup G]

private def degreeSign (j : ℤ) : ℤ := if Even j then 1 else -1

@[simp] private theorem degreeSign_zero : degreeSign 0 = 1 := by simp [degreeSign]

private theorem degreeSign_succ (j : ℤ) : degreeSign (j + 1) = -degreeSign j := by
  by_cases h : Even j <;> simp [degreeSign, h]

private theorem degreeSign_pred (j : ℤ) : degreeSign (j - 1) = -degreeSign j := by
  have h := degreeSign_succ (j - 1)
  simpa [show j - 1 + 1 = j by omega] using (congrArg Neg.neg h).symm

/-- The cycle inclusion on degree-indexed group coordinates. A cycle in degree
`j` contributes to terms in degrees `j - 1` and `j`. -/
def cycleIncidence : (ℤ →₀ G) →+ (ℤ →₀ G) :=
  AddMonoidHom.id _ + (Finsupp.domCongr (Equiv.subRight (1 : ℤ))).toAddMonoidHom

@[simp] private theorem cycleIncidence_apply (x : ℤ →₀ G) (j : ℤ) :
    cycleIncidence G x j = x j + x (j + 1) := by
  simp [cycleIncidence, Finsupp.equivMapDomain_apply]

private theorem cycleIncidence_single (j : ℤ) (g : G) :
    cycleIncidence G (Finsupp.single j g) =
      Finsupp.single j g + Finsupp.single (j - 1) g := by
  simp [cycleIncidence, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_single]

/-- The alternating-sum homomorphism on degree-indexed group coordinates. -/
def eulerSum : (ℤ →₀ G) →+ G :=
  Finsupp.liftAddHom (fun j =>
    { toFun := fun x => degreeSign j • x
      map_zero' := smul_zero _
      map_add' := smul_add _ })

@[simp] private theorem eulerSum_single (j : ℤ) (g : G) :
    eulerSum G (Finsupp.single j g) = degreeSign j • g :=
  Finsupp.liftAddHom_apply_single _ _ _

private theorem eulerSum_degreeZero (g : G) : eulerSum G (Finsupp.single 0 g) = g := by simp

private theorem eulerSum_cycleIncidence (x : ℤ →₀ G) :
    eulerSum G (cycleIncidence G x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single j g => simp [cycleIncidence_single, degreeSign_pred]

private theorem cycleIncidence_injective : Function.Injective (cycleIncidence G) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  by_contra hn
  have hne : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hn
  let j := x.support.max' hne
  have hj : x j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have hz : x (j + 1) = 0 := by
    by_contra hn'
    have hh := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hn')
    change j + 1 ≤ j at hh
    omega
  have he := congrArg (fun y : ℤ →₀ G => y j) hx
  exact hj (by simpa [hz] using he)

private theorem single_sub_euler_mem_range (j : ℤ) (g : G) :
    Finsupp.single j g - Finsupp.single 0 (degreeSign j • g) ∈
      (cycleIncidence G).range := by
  induction j using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hs : cycleIncidence G (Finsupp.single ((k : ℤ) + 1) g) ∈
        (cycleIncidence G).range := ⟨_, rfl⟩
    have h := (cycleIncidence G).range.sub_mem hs ih
    rw [cycleIncidence_single, show (k : ℤ) + 1 - 1 = k by omega] at h
    convert h using 1
    rw [degreeSign_succ, neg_zsmul, Finsupp.single_neg]
    abel
  | pred k ih =>
    have hs : cycleIncidence G (Finsupp.single (-(k : ℤ)) g) ∈
        (cycleIncidence G).range := ⟨_, rfl⟩
    have h := (cycleIncidence G).range.sub_mem hs ih
    rw [cycleIncidence_single] at h
    convert h using 1
    rw [degreeSign_pred, neg_zsmul, Finsupp.single_neg]
    abel

/-- The alternating sum is the quotient by the cycle incidence map, with a
section in degree zero. This formulation uses finite support, so extension of
an interval leaves every family's image in the calculation unchanged. -/
private theorem cycleIncidence_range_eq_eulerSum_ker :
    (cycleIncidence G).range = (eulerSum G).ker := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    exact eulerSum_cycleIncidence G x
  · intro y hy
    have h : y - Finsupp.single 0 (eulerSum G y) ∈ (cycleIncidence G).range := by
      clear hy
      induction y using Finsupp.induction_linear with
      | zero => simp
      | single j g => simpa using single_sub_euler_mem_range G j g
      | add x z hx hz =>
        rw [map_add, Finsupp.single_add, add_sub_add_comm]
        exact (cycleIncidence G).range.add_mem hx hz
    rwa [show eulerSum G y = 0 from hy, Finsupp.single_zero, sub_zero] at h

/-- In the quotient presentation supplied by localization on a homotopy group,
the degree-zero inclusion induces the isomorphism. -/
theorem degreeZero_bijective_of_euler_presentation {H : Type*} [AddCommGroup H]
    (f : (ℤ →₀ G) →+ H) (hf : Function.Surjective f)
    (hk : f.ker = (cycleIncidence G).range) :
    Function.Bijective (fun x => f (Finsupp.single 0 x)) := by
  have hker := hk.trans (cycleIncidence_range_eq_eulerSum_ker G)
  refine ⟨?_, ?_⟩
  · intro x y he
    change f (Finsupp.single 0 x) = f (Finsupp.single 0 y) at he
    have hh : Finsupp.single 0 x - Finsupp.single 0 y ∈ f.ker := by
      change f _ = 0
      rw [map_sub, he, sub_self]
    rw [hker] at hh
    change eulerSum G _ = 0 at hh
    simpa [sub_eq_zero] using hh
  · intro y
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨eulerSum G x, ?_⟩
    have hh : x - Finsupp.single 0 (eulerSum G x) ∈ f.ker := by
      rw [hker]
      change eulerSum G _ = 0
      simp
    change f _ = 0 at hh
    rw [map_sub, sub_eq_zero] at hh
    exact hh.symm

end Euler

/-- A finite family of bounded complexes has one symmetric interval of support.
In particular this applies to the objects of any finite diagram of complexes. -/
private theorem exists_common_support {J : Type*} [Finite J]
    {E : Type*} [Category* E] [Preadditive E]
    (K : J → CochainComplex E ℤ) (hK : ∀ j, IsBounded (K j)) :
    ∃ n : ℕ, ∀ j : J, IsSupported (-(n : ℤ)) n (K j) := by
  classical
  let := Fintype.ofFinite J
  choose a b hab using hK
  let n := Finset.univ.sup (fun j => max (a j).natAbs (b j).natAbs)
  refine ⟨n, fun j d hd => hab j d ?_⟩
  have hj : max (a j).natAbs (b j).natAbs ≤ n :=
    Finset.le_sup (f := fun j => max (a j).natAbs (b j).natAbs) (Finset.mem_univ j)
  have ha : (a j).natAbs ≤ n := (le_max_left _ _).trans hj
  have hb : (b j).natAbs ≤ n := (le_max_right _ _).trans hj
  omega


section SupportStages

open Waldhausen

private def withChosenZero {C : Type u} [Category.{u} C]
    (W : WaldhausenStructure C) (Z : C) (hZ : IsZero Z) : WaldhausenStructure C where
  __ := W
  zero := Z
  zeroIsZero := hZ
  cofibration_from_zero X f := by
    let e := hZ.iso W.zeroIsZero
    have h := W.cofibrations.comp_mem e.hom (e.inv ≫ f)
      (W.isomorphisms_le_cofibrations _ inferInstance)
      (W.cofibration_from_zero X (e.inv ≫ f))
    simpa [e] using h

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {i : E ⥤ A} [i.Additive]
  {D : ExactStructureData E} (h : Embedding D i) (s : Bool)
  (V : WaldhausenStructure (Complexes i none s))

private abbrev lowerDegree (n : ℕ) : ℤ := -((n : ℤ) + 1)
private abbrev upperDegree (n : ℕ) : ℤ := (n : ℤ) + 1
private abbrev windowOfNat (n : ℕ) : Option (ℤ × ℤ) := some (lowerDegree n, upperDegree n)

omit [HasFiniteBiproducts E] in
private theorem window_mono {n m : ℕ} (hn : n ≤ m) :
    objects i (windowOfNat n) s ≤ objects i (windowOfNat m) s := by
  intro X hX
  refine ⟨fun j hj => hX.1 j ?_, hX.2⟩
  change j < lowerDegree m ∨ upperDegree m < j at hj
  dsimp only [lowerDegree, upperDegree] at *
  omega

omit [HasFiniteBiproducts E] in
private theorem window_le_bounded (n : ℕ) :
    objects i (windowOfNat n) s ≤ objects i none s :=
  fun _ hX => ⟨⟨_, _, hX.1⟩, hX.2⟩

private def supportInterval (a b : ℤ) : WaldhausenCat.{u} := by
  let := h.full
  let := h.faithful
  let P := objects i (some (a, b)) s
  let H : P ≤ objects i none s := fun _ hX => ⟨⟨a, b, hX.1⟩, hX.2⟩
  let Z : P.FullSubcategory := ⟨V.zero.obj, by
    refine ⟨fun j _ => ?_, V.zero.property.2⟩
    exact ((objects i none s).ι ⋙ HomologicalComplex.eval E (.up ℤ) j).map_isZero V.zeroIsZero⟩
  have hZ : IsZero Z :=
    IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ιOfLE H)
      Z (show IsZero ((ObjectProperty.ιOfLE H).obj Z) from V.zeroIsZero)
  exact WaldhausenCat.of (withChosenZero (waldhausenIso (window := some (a, b)) (acyclic := s) h) Z hZ)

private abbrev supportStage (n : ℕ) : WaldhausenCat.{u} :=
  supportInterval h s V (lowerDegree n) (upperDegree n)

omit [HasFiniteBiproducts E] in
private theorem isIso_ιOfLE_iff {P Q : ObjectProperty (CochainComplex E ℤ)} (H : P ≤ Q)
    {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    IsIso ((ObjectProperty.ιOfLE H).map f) ↔ IsIso f :=
  ⟨fun hf => by let := hf; exact isIso_of_reflects_iso _ (ObjectProperty.ιOfLE H),
    fun hf => by let := hf; infer_instance⟩

private def supportStageMap {n m : ℕ} (hn : n ≤ m) :
    supportStage h s V n ⟶ supportStage h s V m := by
  refine ⟨ObjectProperty.ιOfLE (window_mono s hn), ?_, rfl⟩
  refine complexInclusion_isExact h _ rfl rfl ?_
  intro X Y f hf
  exact (isIso_ιOfLE_iff _ _).2 hf

private def supportStageToBounded (hc : V.cofibrations = cofibrations D)
    (hv : V.weakEquivalences = v) (n : ℕ) :
    supportStage h s V n ⟶ WaldhausenCat.of V := by
  refine ⟨ObjectProperty.ιOfLE (window_le_bounded s n), ?_, rfl⟩
  refine complexInclusion_isExact h _ rfl hc ?_
  intro X Y f hf
  rw [hv]
  exact (isIso_ιOfLE_iff _ _).2 hf

private def supportDiagram : ULift.{u} ℕ ⥤ WaldhausenCat.{u} where
  obj n := supportStage h s V n.down
  map {n m} f := supportStageMap h s V (show n.down ≤ m.down from (leOfHom f : n ≤ m))
  map_id _ := StrictExact.ext_functor rfl
  map_comp _ _ := StrictExact.ext_functor rfl

private def supportCocone (hc : V.cofibrations = cofibrations D)
    (hv : V.weakEquivalences = v) : Cocone (supportDiagram h s V) where
  pt := WaldhausenCat.of V
  ι :=
    { app n := supportStageToBounded h s V hc hv n.down
      naturality _ _ _ := StrictExact.ext_functor rfl }

private theorem supportCocone_covers (hc : V.cofibrations = cofibrations D)
    (hv : V.weakEquivalences = v) : CoversFiniteFamilies (supportCocone h s V hc hv) := by
  intro L _ x
  obtain ⟨n, hn⟩ := exists_common_support (fun j => (x j).obj) (fun j => (x j).property.1)
  refine ⟨⟨n⟩, fun j => ⟨⟨(x j).obj, ?_, (x j).property.2⟩, rfl⟩⟩
  intro d hd
  apply hn j d
  change d < lowerDegree n ∨ upperDegree n < d at hd
  dsimp only [lowerDegree, upperDegree] at hd
  omega

private theorem supportCocone_exactEmbedding (hc : V.cofibrations = cofibrations D)
    (hv : V.weakEquivalences = v) (n : ULift.{u} ℕ) :
    ExactEmbedding ((supportCocone h s V hc hv).ι.app n) := by
  let H := window_le_bounded (i := i) s n.down
  refine ⟨inferInstanceAs (ObjectProperty.ιOfLE H).Full,
    inferInstanceAs (ObjectProperty.ιOfLE H).Faithful, ?_, ?_, ?_⟩
  · intro X Y e
    exact ObjectProperty.FullSubcategory.ext
      (congrArg (fun T : Complexes i none s => T.obj) e)
  · intro X Y f hf
    change V.cofibrations ((ObjectProperty.ιOfLE H).map f) at hf
    rw [hc] at hf
    exact hf
  · intro X Y f hf
    change V.weakEquivalences ((ObjectProperty.ιOfLE H).map f) at hf
    rw [hv] at hf
    exact (isIso_ιOfLE_iff _ _).1 hf

variable [RelativeSModels.{u}]

/-- The symmetric support filtration recovers the iterated nerve of the
bounded category, both for all complexes and for the acyclic subcategory. -/
private def supportNerveColimit (hc : V.cofibrations = cofibrations D)
    (hv : V.weakEquivalences = v) (r : ℕ) :
    IsColimit ((iteratedNerve r).mapCocone (supportCocone h s V hc hv)) :=
  iteratedNerve_isColimit (supportCocone_covers h s V hc hv)
    (supportCocone_exactEmbedding h s V hc hv) r


open TopologyModelSpec
open FilteredNervesSpec (laterPoint pointedLeg groupCocone)
open private groupCocone_surjective from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FilteredNerves

omit [RelativeSModels] in
private theorem piSuccMap_cast {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x x' : X} {y y' : Y} (f : BasedMap x y) (g : BasedMap x' y')
    (ex : x = x') (ey : y = y') (e : f.map = g.map) (n : ℕ) (z : PiSucc n x) :
    cast (congrArg (PiSucc n) ey) (piSuccMap n f z) =
      piSuccMap n g (cast (congrArg (PiSucc n) ex) z) := by
  subst x'
  subst y'
  cases f
  cases g
  cases e
  rfl

/-- Every based positive homotopy class in the realized bounded S-nerve
is represented by a class in a symmetric support window. -/
private theorem supportRealization_surjective
    (hc : V.cofibrations = cofibrations D) (hv : V.weakEquivalences = v)
    (r n : ℕ) (z : PiSucc n (iteratedBasepoint r (WaldhausenCat.of V))) :
    ∃ (k : ℕ) (a : PiSucc n (iteratedBasepoint r (supportStage h s V k))),
      piSuccMap n (iteratedBasedMap r (supportStageToBounded h s V hc hv k)) a = z := by
  let T := supportDiagram h s V
  let c := (iteratedNerve r).mapCocone (supportCocone h s V hc hv)
  let j₀ : ULift.{u} ℕ := ⟨0⟩
  let x := iteratedBasepoint r (T.obj j₀)
  have ey : realization.map (c.ι.app j₀) x = iteratedBasepoint r (WaldhausenCat.of V) :=
    (iteratedBasedMap r (supportStageToBounded h s V hc hv 0)).point
  let z' := cast (congrArg (PiSucc n) ey.symm) z
  obtain ⟨j, a, ha⟩ :=
    groupCocone_surjective (supportNerveColimit h s V hc hv r) x n z'
  let k : ℕ := j.right.down
  have ex : laterPoint (T ⋙ iteratedNerve r) x j = iteratedBasepoint r (T.obj j.right) :=
    (iteratedBasedMap r (T.map j.hom)).point
  let a' := cast (congrArg (PiSucc n) ex) a
  refine ⟨k, a', ?_⟩
  have e := piSuccMap_cast (pointedLeg c x j)
    (iteratedBasedMap r (supportStageToBounded h s V hc hv k)) ex ey rfl n a
  change piSuccMap n (pointedLeg c x j) a = z' at ha
  have ez : cast (congrArg (PiSucc n) ey) z' = z :=
    cast_cast (congrArg (PiSucc n) ey.symm) (congrArg (PiSucc n) ey) z
  exact e.symm.trans ((congrArg (cast (congrArg (PiSucc n) ey)) ha).trans ez)

end SupportStages


section CycleSequences

open CycleSpec HomologicalComplex

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {i : E ⥤ A}
  [i.Additive] [i.Faithful] {D : ExactStructureData E}
  {a b : ℤ}

/-- The pointwise cycle conflations have natural inclusion and projection maps.
Their naturality follows from the cycle identifications in the ambient category. -/
private theorem cycleTerm_natural (Z : CycleFunctors i a b) (hZ : Z.ExactData (D := D)) (j : ℤ) :
    ∃ (inc : Z.cycle j ⟶ evaluation i (some (a, b)) true j)
      (pr : evaluation i (some (a, b)) true j ⟶ Z.cycle (j + 1)),
      ∀ X, ∃ h : inc.app X ≫ pr.app X = 0,
        D.IsConflation (ShortComplex.mk (inc.app X) (pr.app X) h) := by
  choose f g hz hex hf hg using fun X : IntervalAcyclic i a b => hZ.2.2 X j
  let F := inclusion i (some (a, b)) true
  have f_nat {X Y : IntervalAcyclic i a b} (k : X ⟶ Y) :
      (Z.cycle j).map k ≫ f Y = f X ≫ k.hom.f j := by
    apply i.map_injective
    rw [i.map_comp, i.map_comp, hf X, hf Y]
    have h := (Z.ambientIso j).hom.naturality k
    change i.map ((Z.cycle j).map k) ≫ (Z.ambientIso j).hom.app Y =
      (Z.ambientIso j).hom.app X ≫ cyclesMap (F.map k) j at h
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ (F.obj Y).iCycles j) h).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun m => (Z.ambientIso j).hom.app X ≫ m) (cyclesMap_i (F.map k) j)).trans
            (Category.assoc _ _ _).symm)))
  have g_nat {X Y : IntervalAcyclic i a b} (k : X ⟶ Y) :
      k.hom.f j ≫ g Y = g X ≫ (Z.cycle (j + 1)).map k := by
    apply i.map_injective
    rw [i.map_comp, i.map_comp, hg X, hg Y]
    have hm : (F.obj X).toCycles j (j + 1) ≫ cyclesMap (F.map k) (j + 1) =
        (F.map k).f j ≫ (F.obj Y).toCycles j (j + 1) := by
      rw [← cancel_mono ((F.obj Y).iCycles (j + 1)), Category.assoc, Category.assoc,
        cyclesMap_i, ← Category.assoc, toCycles_i, toCycles_i]
      exact ((F.map k).comm j (j + 1)).symm
    have h := (Z.ambientIso (j + 1)).inv.naturality k
    change cyclesMap (F.map k) (j + 1) ≫ (Z.ambientIso (j + 1)).inv.app Y =
      (Z.ambientIso (j + 1)).inv.app X ≫ i.map ((Z.cycle (j + 1)).map k) at h
    change (F.map k).f j ≫ (F.obj Y).toCycles j (j + 1) ≫ (Z.ambientIso (j + 1)).inv.app Y =
      ((F.obj X).toCycles j (j + 1) ≫ (Z.ambientIso (j + 1)).inv.app X) ≫
        i.map ((Z.cycle (j + 1)).map k)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ (Z.ambientIso (j + 1)).inv.app Y) hm.symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun m => (F.obj X).toCycles j (j + 1) ≫ m) h).trans
            (Category.assoc _ _ _).symm)))
  let inc : Z.cycle j ⟶ evaluation i (some (a, b)) true j := ⟨f, fun _ _ k => f_nat k⟩
  let pr : evaluation i (some (a, b)) true j ⟶ Z.cycle (j + 1) := ⟨g, fun _ _ k => g_nat k⟩
  exact ⟨inc, pr, fun X => ⟨hz X, hex X⟩⟩


open Waldhausen
open private zero_pushout_iff latching_inflation from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Complexes.RelativeFlags

variable [i.Full]

private theorem complexes_isoExactToBase
    (h : Embedding D i) {win : Option (ℤ × ℤ)} {s : Bool}
    (V : WaldhausenStructure (Complexes i win s))
    (hV : V.cofibrations = cofibrations D ∧ V.weakEquivalences = v)
    (W : WaldhausenStructure E) (hW : Specs.C10Terms.ExactIsoModel D W)
    (F : Complexes i win s ⥤ E)
    (hF : ∃ hh : F.Additive, letI := hh
      ∀ T : ShortComplex (Complexes i win s), conflations D T →
        D.IsConflation (T.map F)) :
    IsExact V W F := by
  let := hasFiniteBiproducts (window := win) (acyclic := s) h
  let D' := exactStructure (window := win) (acyclic := s) h
  obtain ⟨hf, hx⟩ := hF
  let := hf
  have hf' : D'.IsExactFunctor D F := ⟨hf, fun {T} => hx T⟩
  refine ⟨F.map_isZero V.zeroIsZero, ?_, ?_, ?_⟩
  · intro X Y f hf
    rw [hV.1] at hf
    rw [hW.1]
    exact hf'.map_admissibleMono ((cofibrations_iff h f).mp hf)
  · intro X Y f hf
    have : IsIso f := by rw [hV.2] at hf; exact hf
    rw [hW.2]
    exact inferInstanceAs (IsIso (F.map f))
  · intro X Y Z P f g l r hf hs
    rw [hV.1] at hf
    exact hf'.map_admissible_pushout ((cofibrations_iff h f).mp hf) hs

/-- The canonical cycle-term conflations satisfy the relative condition of
Waldhausen additivity because the quotient map of a cofibration is admissible. -/
private theorem cycleTerm_exactSequence (h : Embedding D i)
    (V : WaldhausenStructure (IntervalAcyclic i a b)) (hV : IsIntervalStructure D V)
    (W : WaldhausenStructure E) (hW : Specs.C10Terms.ExactIsoModel D W)
    (Z : CycleFunctors i a b) (hZ : Z.ExactData (D := D)) (j : ℤ) :
    ∃ (h₁ : IsExact V W (Z.cycle j))
      (hm : IsExact V W (evaluation i (some (a, b)) true j))
      (h₃ : IsExact V W (Z.cycle (j + 1)))
      (inc : Z.cycle j ⟶ evaluation i (some (a, b)) true j)
      (pr : evaluation i (some (a, b)) true j ⟶ Z.cycle (j + 1)),
      _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence V W
        (F' := ⟨Z.cycle j, h₁⟩) (F := ⟨evaluation i (some (a, b)) true j, hm⟩)
        (F'' := ⟨Z.cycle (j + 1), h₃⟩) inc pr := by
  let DW : ExactStructure E := D
  let h₁ := complexes_isoExactToBase h V hV W hW (Z.cycle j) (hZ.1 j)
  let hm := complexes_isoExactToBase h V hV W hW (evaluation i (some (a, b)) true j)
    ⟨inferInstance, fun _ hs => hs j⟩
  let h₃ := complexes_isoExactToBase h V hV W hW (Z.cycle (j + 1)) (hZ.1 (j + 1))
  obtain ⟨inc, pr, hex⟩ := cycleTerm_natural Z hZ j
  refine ⟨h₁, hm, h₃, inc, pr, ?_, ?_⟩
  · intro X
    obtain ⟨hz, hc⟩ := hex X
    exact ⟨hW.1.symm ▸ DW.admissibleMono_f hc, (zero_pushout_iff W.zeroIsZero hz).2 (DW.isCokernel hc)⟩
  · intro X Y f hf
    obtain ⟨hzX, hcX⟩ := hex X
    obtain ⟨hzY, hcY⟩ := hex Y
    let φ : ShortComplex.mk _ _ hzX ⟶ ShortComplex.mk _ _ hzY :=
      ShortComplex.homMk ((Z.cycle j).map f) ((evaluation i (some (a, b)) true j).map f)
        ((Z.cycle (j + 1)).map f) (inc.naturality f) (pr.naturality f)
    have hq : DW.AdmissibleMono φ.τ₃ := by
      have hr : W.cofibrations φ.τ₃ := h₃.2.1 _ hf
      rw [hW.1] at hr
      exact hr
    obtain ⟨P, l, r, hp, hr⟩ := latching_inflation DW hcX hcY φ hq
    exact ⟨P, l, r, hp, hW.1.symm ▸ hr⟩

/-- Waldhausen additivity identifies each actual term homomorphism with the
sum of the two adjacent cycle homomorphisms. -/
private theorem cycleTerm_groupFormula [RelativeSModels.{u}]
    (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K)
    (h : Embedding D i)
    (V : WaldhausenStructure (IntervalAcyclic i a b)) (hV : IsIntervalStructure D V)
    (W : WaldhausenStructure E) (hW : Specs.C10Terms.ExactIsoModel D W)
    (hprod : Specs.C10Terms.SpectrumFamilyProduct K (WaldhausenCat.of W) 2)
    (Z : CycleFunctors i a b) (hZ : Z.ExactData (D := D)) (j : ℤ) (r n : ℕ) :
    ∃ (h₁ : IsExact V W (Z.cycle j))
      (hm : IsExact V W (evaluation i (some (a, b)) true j))
      (h₃ : IsExact V W (Z.cycle (j + 1))),
      let C := WaldhausenCat.of V
      let B := WaldhausenCat.of W
      ∀ x : (positiveHomotopyGroup r n).obj C,
        groupMap r n (C := C) (D := B) (evaluation i (some (a, b)) true j) hm x =
          groupMap r n (C := C) (D := B) (Z.cycle j) h₁ x *
          groupMap r n (C := C) (D := B) (Z.cycle (j + 1)) h₃ x := by
  let C := WaldhausenCat.of V
  let B := WaldhausenCat.of W
  obtain ⟨h₁, hm, h₃, inc, pr, hseq⟩ := cycleTerm_exactSequence h V hV W hW Z hZ j
  obtain ⟨hs, he⟩ := @laws.2.2.2.2 C B
    ⟨Z.cycle j, h₁⟩ ⟨evaluation i (some (a, b)) true j, hm⟩ ⟨Z.cycle (j + 1), h₃⟩ inc pr hseq
  have hg := congrArg (fun f => (stableHomotopyGroup (r + 1) n).map f) he
  have hh := (stableHomotopyGroup_map K _ _ r n).symm.trans
    (hg.trans (stableHomotopyGroup_map K _ _ r n))
  exact ⟨h₁, hm, h₃, fun x => (ConcreteCategory.congr_hom hh x).trans
    (sumFunctors_groupMap K laws hprod h₁ h₃ r n x)⟩

end CycleSequences


/-- Proofs of the adjoint structure maps do not enter the family comparison. -/
private theorem familyProduct_changeModels {M M' : RelativeSModels.{u}}
    (K : @WaldhausenSpectrumStructure.{u} M) (K' : @WaldhausenSpectrumStructure.{u} M')
    (C : WaldhausenCat.{u}) (m : ℕ)
    (h : @Specs.C10Terms.SpectrumFamilyProduct M K C m) :
    @Specs.C10Terms.SpectrumFamilyProduct M' K' C m := by
  obtain ⟨hp, h⟩ := h
  refine ⟨hp, fun r => ?_⟩
  cases r with
  | zero => exact h 0
  | succ n => exact h (n + 1)

private theorem familyProduct_of_termCounts [RelativeSModels.{u}]
    (K : WaldhausenSpectrumStructure.{u}) (C : WaldhausenCat.{u})
    (h : ∀ a b : ℤ, a ≤ b → Specs.C10Terms.SpectrumFamilyProduct K C (termCount a b))
    (m : ℕ) (hm : 0 < m) :
    Specs.C10Terms.SpectrumFamilyProduct K C m := by
  have he : termCount 0 ((m : ℤ) - 1) = m := by unfold termCount; omega
  exact he ▸ h 0 ((m : ℤ) - 1) (by omega)

section TermCoordinates

open Waldhausen TopologyModelSpec
open Specs.C10Terms (TermSpectrumEquivalence ExactIsoModel SpectrumFamilyProduct)

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {i : E ⥤ A} {D : ExactStructureData E}

/-- The term equivalence presents the positive homotopy groups by the
homomorphisms of the individual term evaluations. -/
private theorem termHomotopyCoordinates (ht : TermSpectrumEquivalence.{u,u',v'})
    (h : Embedding D i) :
    letI := h.additive
    ∃ (M : RelativeSModels.{u}), letI := M
    ∃ (K : WaldhausenSpectrumStructure.{u}) (W : WaldhausenStructure E)
      (V : ∀ a b : ℤ, WaldhausenStructure (Interval i a b)),
      StableSpectrumLaws K ∧ ExactIsoModel D W ∧
      (∀ a b, (V a b).cofibrations = cofibrations D ∧ (V a b).weakEquivalences = v) ∧
      (∀ m : ℕ, 0 < m → SpectrumFamilyProduct K (WaldhausenCat.of W) m) ∧
      ∀ a b : ℤ, a ≤ b → ∀ r n : ℕ,
        let C := WaldhausenCat.of (V a b)
        let B := WaldhausenCat.of W
        ∃ he : ∀ t : Fin (termCount a b), IsExact (V a b) W
            (evaluation i (some (a, b)) false (termDegree t)),
          Function.Bijective (fun x : (positiveHomotopyGroup r n).obj C =>
            fun t => groupMap r n (C := C) (D := B)
              (evaluation i (some (a, b)) false (termDegree t)) (he t) x) := by
  obtain ⟨M, K, laws, ht⟩ := ht
  let := M
  let := h.additive
  obtain ⟨W, V, hW, hV, hprod, hQ, hZ, hinv, _, _⟩ := ht h
  refine ⟨M, K, W, V, laws, hW, hV, familyProduct_of_termCounts K (WaldhausenCat.of W) hprod, ?_⟩
  intro a b hab r n
  let C := WaldhausenCat.of (V a b)
  let B := WaldhausenCat.of W
  let P := family B (termCount a b)
  let F : Fin (termCount a b) → C.carrier ⥤ B.carrier :=
    fun t => evaluation i (some (a, b)) false (termDegree t)
  have hb := groupMap_inverse K r n (C := C) (D := P) (termEvaluations i a b) (placeTerms i a b)
    (hQ a b) (hZ a b) (hinv a b hab).1 (hinv a b hab).2
  exact groupMap_family_bijective K laws F (hQ a b) (hprod a b hab) r n hb

end TermCoordinates


section CycleCoordinates

open Waldhausen CycleSpec
open Specs.C10Terms (ExactIsoModel SpectrumFamilyProduct)

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {i : E ⥤ A} {D : ExactStructureData E}

/-- In every nondegenerate interval the cycle equivalence presents the
positive homotopy groups by the individual cycle homomorphisms. -/
private theorem cycleHomotopyCoordinates [M : RelativeSModels.{u}]
    (cyc : CycleSpectrumProduct.{u,u',v'}) (K : WaldhausenSpectrumStructure.{u})
    (h : Embedding D i) (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
    (hprod : ∀ m : ℕ, 0 < m → SpectrumFamilyProduct K (WaldhausenCat.of W) m)
    (V : letI := h.additive
      ∀ a b : ℤ, WaldhausenStructure (IntervalAcyclic i a b))
    (hV : letI := h.additive
      ∀ a b, IsIntervalStructure D (V a b)) :
    letI := h.additive
    ∃ (M' : RelativeSModels.{u}), letI := M'
    ∃ (K' : WaldhausenSpectrumStructure.{u}) (Z : ∀ a b : ℤ, CycleFunctors i a b),
      StableSpectrumLaws K' ∧
      (∀ a b, a < b → (Z a b).ExactData (D := D)) ∧
      (∀ m : ℕ, 0 < m → SpectrumFamilyProduct K' (WaldhausenCat.of W) m) ∧
      ∀ a b : ℤ, a < b → ∀ r n : ℕ,
        let C := WaldhausenCat.of (V a b)
        let B := WaldhausenCat.of W
        ∃ he : ∀ t : Fin (b - a).toNat, IsExact (V a b) W
            ((Z a b).cycle (cycleDegree a b t)),
          Function.Bijective (fun x : (positiveHomotopyGroup r n).obj C =>
            fun t => groupMap r n (C := C) (D := B)
              ((Z a b).cycle (cycleDegree a b t)) (he t) x) := by
  let := h.additive
  obtain ⟨M', K', laws, Z, S, hQ, hS, hdata, hinv, _, _⟩ := cyc h W hW.1 hW.2 V hV
  let := M'
  have hprod' (m : ℕ) (hm : 0 < m) : SpectrumFamilyProduct K' (WaldhausenCat.of W) m :=
    familyProduct_changeModels K K' _ _ (hprod m hm)
  refine ⟨M', K', Z, laws, fun a b hab => (hdata a b hab.le).1, hprod', ?_⟩
  intro a b hab r n
  let C := WaldhausenCat.of (V a b)
  let B := WaldhausenCat.of W
  let P := family B (b - a).toNat
  let F : Fin (b - a).toNat → C.carrier ⥤ B.carrier :=
    fun t => (Z a b).cycle (cycleDegree a b t)
  have hb := groupMap_inverse K' r n (C := C) (D := P) (cycleFamily (Z a b)) (S a b)
    (hQ a b) (hS a b) (hinv a b hab.le).1 (hinv a b hab.le).2
  exact groupMap_family_bijective K' laws F (hQ a b) (hprod' _ (by omega)) r n hb

end CycleCoordinates


private theorem groupMap_eq_one_of_isZero [RelativeSModels.{u}]
    (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K)
    {C D : WaldhausenCat.{u}} (F : C.carrier ⥤ D.carrier)
    (hF : Waldhausen.IsExact C.waldhausen D.waldhausen F)
    (hzero : ∀ X, IsZero (F.obj X)) (r n : ℕ)
    (x : (positiveHomotopyGroup r n).obj C) :
    groupMap r n (C := C) (D := D) F hF x = 1 := by
  let Z : C ⟶ D := constantZero
  let e : F ≅ Z.functor :=
    NatIso.ofComponents (fun X => (hzero X).iso D.waldhausen.zeroIsZero)
      (fun {X Y} _ => (hzero X).eq_of_src _ _)
  exact (ConcreteCategory.congr_hom (groupMap_iso K laws r n hF Z.exactness e) x).trans
    ((ConcreteCategory.congr_hom (positiveHomotopyGroup_map_normalized K laws Z r n) x).trans
      (zero_groupMap_strict r n x))

section IncidenceCoordinates

open Waldhausen CycleSpec
open Specs.C10Terms (ExactIsoModel SpectrumFamilyProduct)

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {i : E ⥤ A} [i.Additive]
  {D : ExactStructureData E} {a b : ℤ}
  [RelativeSModels.{u}]

private def cycleIndex {j : ℤ} (h : a < j ∧ j ≤ b) : Fin (b - a).toNat :=
  ⟨(j - a - 1).toNat, by omega⟩

omit [RelativeSModels] in
private theorem cycleDegree_cycleIndex {j : ℤ} (h : a < j ∧ j ≤ b) :
    cycleDegree a b (cycleIndex h) = j := by
  unfold cycleDegree cycleIndex
  simp only
  omega

private def cycleCoordinate (V : WaldhausenStructure (IntervalAcyclic i a b))
    (W : WaldhausenStructure E) (Z : CycleFunctors i a b)
    (he : ∀ t, IsExact V W (Z.cycle (cycleDegree a b t)))
    (r n : ℕ) (x : (positiveHomotopyGroup r n).obj (WaldhausenCat.of V)) (j : ℤ) :
    (positiveHomotopyGroup r n).obj (WaldhausenCat.of W) :=
  if hj : a < j ∧ j ≤ b then
    groupMap r n (C := WaldhausenCat.of V) (D := WaldhausenCat.of W)
      (Z.cycle (cycleDegree a b (cycleIndex hj))) (he (cycleIndex hj)) x
  else 1

private theorem cycleCoordinate_as_groupMap
    (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K)
    (V : WaldhausenStructure (IntervalAcyclic i a b)) (W : WaldhausenStructure E)
    (Z : CycleFunctors i a b) (hZ : Z.ExactData (D := D))
    (he : ∀ t, IsExact V W (Z.cycle (cycleDegree a b t)))
    {j : ℤ} (hj : a ≤ j ∧ j ≤ b + 1)
    (hf : IsExact V W (Z.cycle j))
    (r n : ℕ) (x : (positiveHomotopyGroup r n).obj (WaldhausenCat.of V)) :
    cycleCoordinate V W Z he r n x j =
      groupMap r n (C := WaldhausenCat.of V) (D := WaldhausenCat.of W) (Z.cycle j) hf x := by
  unfold cycleCoordinate
  split_ifs with hj'
  · have h := cycleDegree_cycleIndex hj'
    have e : Z.cycle (cycleDegree a b (cycleIndex hj')) ≅ Z.cycle j :=
      eqToIso (congrArg Z.cycle h)
    exact ConcreteCategory.congr_hom (groupMap_iso K laws r n (he (cycleIndex hj')) hf e) x
  · have hz : j = a ∨ j = b + 1 := by omega
    have h0 (X : IntervalAcyclic i a b) : IsZero ((Z.cycle j).obj X) := by
      rcases hz with rfl | rfl
      · exact (hZ.2.1 X).1
      · exact (hZ.2.1 X).2
    exact (groupMap_eq_one_of_isZero K laws (C := WaldhausenCat.of V) (D := WaldhausenCat.of W)
      (Z.cycle j) hf h0 r n x).symm

private abbrev intervalAcyclicInclusion : IntervalAcyclic i a b ⥤ Interval i a b :=
  ObjectProperty.ιOfLE (fun X hX => ⟨hX.1, by simp⟩)

/-- In term and cycle coordinates, the inclusion has the two neighboring
contributions once each, including the zeros at the ends of the interval. -/
private theorem interval_inclusion_coordinate (K : WaldhausenSpectrumStructure.{u})
    (laws : StableSpectrumLaws K) (h : Embedding D i)
    (U : WaldhausenStructure (IntervalAcyclic i a b)) (hU : IsIntervalStructure D U)
    (V : WaldhausenStructure (Interval i a b))
    (hc : V.cofibrations = cofibrations D) (hw : V.weakEquivalences = v)
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
    (hprod : SpectrumFamilyProduct K (WaldhausenCat.of W) 2)
    (Z : CycleFunctors i a b) (hZ : Z.ExactData (D := D))
    (hu : ∀ t, IsExact U W (Z.cycle (cycleDegree a b t)))
    (hv : ∀ t : Fin (termCount a b), IsExact V W (evaluation i (some (a,b)) false (termDegree t))) :
    ∃ hJ : IsExact U V intervalAcyclicInclusion,
      let C := WaldhausenCat.of U
      let T := WaldhausenCat.of V
      let B := WaldhausenCat.of W
      ∀ (r n : ℕ) (x : (positiveHomotopyGroup r n).obj C) (t : Fin (termCount a b)),
        groupMap r n (C := T) (D := B) (evaluation i (some (a,b)) false (termDegree t)) (hv t)
          (groupMap r n (C := C) (D := T) intervalAcyclicInclusion hJ x) =
        cycleCoordinate U W Z hu r n x (termDegree t) *
          cycleCoordinate U W Z hu r n x (termDegree t + 1) := by
  let C := WaldhausenCat.of U
  let T := WaldhausenCat.of V
  let B := WaldhausenCat.of W
  let := h.full
  let := h.faithful
  have hJ : IsExact U V intervalAcyclicInclusion := by
    unfold intervalAcyclicInclusion
    refine complexInclusion_isExact h _ hU.1 hc ?_
    intro X Y f hf
    rw [hU.2] at hf
    rw [hw]
    have : IsIso f := hf
    change IsIso (intervalAcyclicInclusion.map f)
    infer_instance
  refine ⟨hJ, fun r n x t => ?_⟩
  let j := termDegree t
  have hj : a ≤ j ∧ j ≤ b := termDegree_mem t
  obtain ⟨h₁, hm, h₃, hformula⟩ := cycleTerm_groupFormula K laws h U hU W hW hprod Z hZ j r n
  have hcomp := ConcreteCategory.congr_hom
    (groupMap_comp K laws r n (C := C) (D := T) (T := B)
      intervalAcyclicInclusion (evaluation i (some (a,b)) false j) hJ (hv t)) x
  refine hcomp.symm.trans ((hformula x).trans ?_)
  exact congrArg₂ (· * ·)
    (cycleCoordinate_as_groupMap K laws U W Z hZ hu ⟨hj.1, by omega⟩ h₁ r n x).symm
    (cycleCoordinate_as_groupMap K laws U W Z hZ hu ⟨by omega, by omega⟩ h₃ r n x).symm

end IncidenceCoordinates


section BoundedCoordinates

open Waldhausen TopologyModelSpec
open Specs.C10Terms (ExactIsoModel)

private theorem identity_exact_of_le {C : Type u} [Category.{u} C]
    (W V : WaldhausenStructure C)
    (hc : W.cofibrations ≤ V.cofibrations) (hv : W.weakEquivalences ≤ V.weakEquivalences) :
    IsExact W V (𝟭 C) := by
  exact ⟨W.zeroIsZero, fun {_ _} f hf => hc f hf,
    fun {_ _} f hf => hv f hf, fun {_ _ _ _ _ _ _ _} _ hj => hj⟩

variable [RelativeSModels.{u}]

private theorem groupMap_identity_change_bijective (K : WaldhausenSpectrumStructure.{u})
    (laws : StableSpectrumLaws K) {C : Type u} [Category.{u} C]
    (W V : WaldhausenStructure C) (hc : W.cofibrations = V.cofibrations)
    (hv : W.weakEquivalences = V.weakEquivalences) (r n : ℕ) :
    Function.Bijective (groupMap r n (C := WaldhausenCat.of W) (D := WaldhausenCat.of V)
      (𝟭 C) (identity_exact_of_le W V (le_of_eq hc) (le_of_eq hv))) := by
  let X := WaldhausenCat.of W
  let Y := WaldhausenCat.of V
  let i := identity_exact_of_le W V (le_of_eq hc) (le_of_eq hv)
  let j := identity_exact_of_le V W (le_of_eq hc.symm) (le_of_eq hv.symm)
  have e := (groupMap_comp K laws r n (C := X) (D := Y) (T := X) (𝟭 C) (𝟭 C) i j).symm.trans
    (groupMap_id K laws r n X)
  have d := (groupMap_comp K laws r n (C := Y) (D := X) (T := Y) (𝟭 C) (𝟭 C) j i).symm.trans
    (groupMap_id K laws r n Y)
  exact ⟨Function.LeftInverse.injective (fun a => ConcreteCategory.congr_hom e a),
    Function.RightInverse.surjective (fun a => ConcreteCategory.congr_hom d a)⟩

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {i : E ⥤ A} [i.Additive]
  {D : ExactStructureData E}

omit [RelativeSModels] in
private theorem evaluation_waldhausenExact (h : Embedding D i)
    {win : Option (ℤ × ℤ)} {s : Bool} (V : WaldhausenStructure (Complexes i win s))
    (hV : V.cofibrations = cofibrations D ∧ V.weakEquivalences = v)
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W) (j : ℤ) :
    IsExact V W (evaluation i win s j) := by
  let := h.full
  let := h.faithful
  exact complexes_isoExactToBase h V hV W hW (evaluation i win s j)
    ⟨inferInstance, fun T hT => hT j⟩

private abbrev termGroupMap (h : Embedding D i) {win : Option (ℤ × ℤ)} {s : Bool}
    (V : WaldhausenStructure (Complexes i win s))
    (hV : V.cofibrations = cofibrations D ∧ V.weakEquivalences = v)
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W) (r n : ℕ) (j : ℤ) :=
  groupMap r n (C := WaldhausenCat.of V) (D := WaldhausenCat.of W) (evaluation i win s j)
    (evaluation_waldhausenExact h V hV W hW j)

private theorem stageTerm_bijective (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K)
    (h : Embedding D i) {a b : ℤ}
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
    (V : WaldhausenStructure (Interval i a b))
    (hV : V.cofibrations = cofibrations D ∧ V.weakEquivalences = v)
    (U : WaldhausenStructure (Interval i a b))
    (hU : U.cofibrations = cofibrations D ∧ U.weakEquivalences = v)
    (r n : ℕ)
    (hbij : Function.Bijective (fun x : (positiveHomotopyGroup r n).obj (WaldhausenCat.of V) =>
      fun t : Fin (termCount a b) => termGroupMap h V hV W hW r n (termDegree t) x)) :
    Function.Bijective (fun x : (positiveHomotopyGroup r n).obj (WaldhausenCat.of U) =>
      fun t : Fin (termCount a b) => termGroupMap h U hU W hW r n (termDegree t) x) := by
  let X := WaldhausenCat.of U
  let Y := WaldhausenCat.of V
  let B := WaldhausenCat.of W
  let hf := identity_exact_of_le U V (le_of_eq (hU.1.trans hV.1.symm))
    (le_of_eq (hU.2.trans hV.2.symm))
  have hi := groupMap_identity_change_bijective K laws U V (hU.1.trans hV.1.symm)
    (hU.2.trans hV.2.symm) r n
  convert hbij.comp hi using 1
  funext x t
  let ev := evaluation i (some (a,b)) false (termDegree t)
  exact ConcreteCategory.congr_hom
    (groupMap_comp K laws r n (C := X) (D := Y) (T := B) (𝟭 _) ev hf
      (evaluation_waldhausenExact h V hV W hW (termDegree t))) x

private theorem supportStage_termFormula (K : WaldhausenSpectrumStructure.{u})
    (laws : StableSpectrumLaws K) (h : Embedding D i)
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
    (V : WaldhausenStructure (Bounded i))
    (hV : V.cofibrations = cofibrations D ∧ V.weakEquivalences = v)
    (k r n : ℕ) (j : ℤ) (x : (positiveHomotopyGroup r n).obj (supportStage h false V k)) :
    termGroupMap h V hV W hW r n j
      ((positiveHomotopyGroup r n).map (supportStageToBounded h false V hV.1 hV.2 k) x) =
    termGroupMap h (supportStage h false V k).waldhausen ⟨rfl, rfl⟩ W hW r n j x := by
  let C := supportStage h false V k
  let T := WaldhausenCat.of V
  let B := WaldhausenCat.of W
  let F := supportStageToBounded h false V hV.1 hV.2 k
  have e := groupMap_comp K laws r n (C := C) (D := T) (T := B) F.functor
    (evaluation i none false j) F.exactness (evaluation_waldhausenExact h V hV W hW j)
  exact (ConcreteCategory.congr_hom
    (e.trans (congrArg (fun f => f ≫ termGroupMap h V hV W hW r n j)
      (positiveHomotopyGroup_map_normalized K laws F r n))) x).symm

private theorem supportStage_termOutside (K : WaldhausenSpectrumStructure.{u})
    (laws : StableSpectrumLaws K) (h : Embedding D i)
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
    (V : WaldhausenStructure (Bounded i))
    (k r n : ℕ) (j : ℤ) (x : (positiveHomotopyGroup r n).obj (supportStage h false V k))
    (hj : j < lowerDegree k ∨ upperDegree k < j) :
    termGroupMap h (supportStage h false V k).waldhausen ⟨rfl,rfl⟩ W hW r n j x = 1 :=
  groupMap_eq_one_of_isZero K laws (C := supportStage h false V k) (D := WaldhausenCat.of W)
    (evaluation i (windowOfNat k) false j) _ (fun X => X.property.1 j hj) r n x

end BoundedCoordinates


/-- Every finite support is strictly above the lower boundary of a symmetric window. -/
private theorem exists_support_window {G : Type*} [Zero G] (x : ℤ →₀ G) :
    ∃ k : ℕ, ∀ j ∈ x.support, lowerDegree k < j ∧ j ≤ upperDegree k := by
  let k := x.support.sup Int.natAbs
  exact ⟨k, fun j hj => by
    have h : j.natAbs ≤ k := Finset.le_sup (f := Int.natAbs) hj
    dsimp only [lowerDegree, upperDegree]
    omega⟩

section BoundedTermPresentation

open Waldhausen TopologyModelSpec
open Specs.C10Terms (ExactIsoModel)

variable [RelativeSModels.{u}]

/-- The degree parameter indexes groups in degrees two and higher. -/
abbrev additiveHomotopyGroup (r n : ℕ) (C : WaldhausenCat.{u}) :=
  Additive (PiSucc (n + 1) (iteratedBasepoint (r + 1) C))

abbrev addGroupMap (r n : ℕ) {C D : WaldhausenCat.{u}} (f : C ⟶ D) :
    additiveHomotopyGroup r n C →+ additiveHomotopyGroup r n D :=
  ((positiveHomotopyGroup r (n + 1)).map f).hom.toAdditive

variable {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {i : E ⥤ A} [i.Additive]
  {D : ExactStructureData E}
  (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K)
  (h : Embedding D i)
  (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
  (V : WaldhausenStructure (Bounded i))
  (hV : V.cofibrations = cofibrations D ∧ V.weakEquivalences = v)
  (r n : ℕ)

private def boundedTermFamily (x : additiveHomotopyGroup r n (WaldhausenCat.of V)) :
    ℤ →₀ additiveHomotopyGroup r n (WaldhausenCat.of W) := by
  let t (j : ℤ) := Additive.ofMul (termGroupMap h V hV W hW r (n + 1) j x.toMul)
  have H : (Function.support t).Finite := by
    obtain ⟨k, z, hz⟩ := supportRealization_surjective h false V hV.1 hV.2 (r + 1) (n + 1) x.toMul
    have hz' : (positiveHomotopyGroup r (n + 1)).map
        (supportStageToBounded h false V hV.1 hV.2 k) z = x.toMul := hz
    apply (Set.finite_Icc (a := lowerDegree k) (b := upperDegree k)).subset
    intro j hj
    by_contra he
    have hn : j < lowerDegree k ∨ upperDegree k < j := by
      change ¬ (lowerDegree k ≤ j ∧ j ≤ upperDegree k) at he
      omega
    have h0 := supportStage_termOutside K laws h W hW V k r (n + 1) j z hn
    have hf := supportStage_termFormula K laws h W hW V hV k r (n + 1) j z
    exact hj (by
      change Additive.ofMul (termGroupMap h V hV W hW r (n + 1) j x.toMul) = 0
      exact congrArg Additive.ofMul ((congrArg (termGroupMap h V hV W hW r (n + 1) j) hz').symm.trans
        (hf.trans h0)))
  exact Finsupp.ofSupportFinite t H

private def boundedTermHom :
    additiveHomotopyGroup r n (WaldhausenCat.of V) →+
      (ℤ →₀ additiveHomotopyGroup r n (WaldhausenCat.of W)) where
  toFun := boundedTermFamily K laws h W hW V hV r n
  map_zero' := Finsupp.ext fun j =>
    congrArg Additive.ofMul (map_one (termGroupMap h V hV W hW r (n + 1) j).hom)
  map_add' x y := Finsupp.ext fun j =>
    congrArg Additive.ofMul (map_mul (termGroupMap h V hV W hW r (n + 1) j).hom x.toMul y.toMul)

private theorem boundedTermHom_apply (x : additiveHomotopyGroup r n (WaldhausenCat.of V)) (j : ℤ) :
    boundedTermHom K laws h W hW V hV r n x j =
      Additive.ofMul (termGroupMap h V hV W hW r (n + 1) j x.toMul) :=
  rfl

private abbrev StageTermBijective : Prop :=
  ∀ k : ℕ,
    let C := supportStage h false V k
    Function.Bijective (fun x : (positiveHomotopyGroup r (n + 1)).obj C =>
      fun t : Fin (termCount (lowerDegree k) (upperDegree k)) =>
        termGroupMap h C.waldhausen ⟨rfl,rfl⟩ W hW r (n + 1) (termDegree t) x)

private theorem boundedTermHom_injective
    (hb : StageTermBijective h W hW V r n) :
    Function.Injective (boundedTermHom K laws h W hW V hV r n) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨k, z, hz⟩ := supportRealization_surjective h false V hV.1 hV.2 (r + 1) (n + 1) x.toMul
  have hz' : (positiveHomotopyGroup r (n + 1)).map
      (supportStageToBounded h false V hV.1 hV.2 k) z = x.toMul := hz
  have hzo : z = 1 := by
    apply (hb k).1
    funext t
    let j := termDegree t
    have e : termGroupMap h V hV W hW r (n + 1) j x.toMul = 1 :=
      congrArg Additive.toMul (congrArg (fun z : ℤ →₀ additiveHomotopyGroup r n
        (WaldhausenCat.of W) => z j) hx)
    exact (supportStage_termFormula K laws h W hW V hV k r (n + 1) j z).symm.trans
      ((congrArg (termGroupMap h V hV W hW r (n + 1) j) hz').trans
        (e.trans (map_one (termGroupMap h (supportStage h false V k).waldhausen ⟨rfl,rfl⟩
          W hW r (n + 1) j).hom).symm))
  exact congrArg Additive.ofMul (hz'.symm.trans
    ((congrArg ((positiveHomotopyGroup r (n + 1)).map (supportStageToBounded h false V hV.1 hV.2 k)) hzo).trans
      (map_one ((positiveHomotopyGroup r (n + 1)).map (supportStageToBounded h false V hV.1 hV.2 k)).hom)))

private theorem boundedTermHom_surjective
    (hb : StageTermBijective h W hW V r n) :
    Function.Surjective (boundedTermHom K laws h W hW V hV r n) := by
  intro y
  obtain ⟨k, hy⟩ := exists_support_window y
  obtain ⟨z, hz⟩ := (hb k).2 (fun t => (y (termDegree t)).toMul)
  let f := supportStageToBounded h false V hV.1 hV.2 k
  refine ⟨addGroupMap r n f (Additive.ofMul z), Finsupp.ext fun j => ?_⟩
  change Additive.ofMul (termGroupMap h V hV W hW r (n + 1) j
    ((positiveHomotopyGroup r (n + 1)).map f z)) = y j
  rw [supportStage_termFormula K laws h W hW V hV k r (n + 1) j z]
  by_cases hj : lowerDegree k ≤ j ∧ j ≤ upperDegree k
  · have he := congrFun hz (termIndex hj)
    change termGroupMap h (supportStage h false V k).waldhausen ⟨rfl,rfl⟩ W hW r (n + 1)
      (termDegree (termIndex hj)) z = (y (termDegree (termIndex hj))).toMul at he
    rw [termDegree_termIndex] at he
    exact congrArg Additive.ofMul he
  · have hj' : j < lowerDegree k ∨ upperDegree k < j := by omega
    have hzero : y j = 0 := Finsupp.notMem_support_iff.mp fun hn => hj ⟨(hy j hn).1.le,(hy j hn).2⟩
    exact (congrArg Additive.ofMul (supportStage_termOutside K laws h W hW V k r (n + 1) j z hj')).trans
      hzero.symm

private def boundedTermEquiv (hb : StageTermBijective h W hW V r n) :
    additiveHomotopyGroup r n (WaldhausenCat.of V) ≃+
      (ℤ →₀ additiveHomotopyGroup r n (WaldhausenCat.of W)) :=
  AddEquiv.ofBijective (boundedTermHom K laws h W hW V hV r n)
    ⟨boundedTermHom_injective K laws h W hW V hV r n hb,
      boundedTermHom_surjective K laws h W hW V hV r n hb⟩

end BoundedTermPresentation


section BoundedIncidence

open Waldhausen CycleSpec TopologyModelSpec
open Specs.C10Terms (ExactIsoModel SpectrumFamilyProduct)

variable [RelativeSModels.{u}]
  {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {i : E ⥤ A} [i.Additive]
  {D : ExactStructureData E}

private abbrev boundedAcyclicInclusion : BoundedAcyclic i ⥤ Bounded i :=
  ObjectProperty.ιOfLE (fun X hX => ⟨hX.1, by simp⟩)

private theorem supportStage_inclusion_map
    (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K) (h : Embedding D i)
    (U : WaldhausenStructure (BoundedAcyclic i))
    (hU : U.cofibrations = cofibrations D ∧ U.weakEquivalences = v)
    (V : WaldhausenStructure (Bounded i))
    (hV : V.cofibrations = cofibrations D ∧ V.weakEquivalences = v)
    (a : WaldhausenCat.of U ⟶ WaldhausenCat.of V) (ha : a.functor = boundedAcyclicInclusion)
    (k r n : ℕ)
    (hJ : IsExact (supportStage h true U k).waldhausen (supportStage h false V k).waldhausen
      intervalAcyclicInclusion)
    (z : (positiveHomotopyGroup r n).obj (supportStage h true U k)) :
    (positiveHomotopyGroup r n).map a
        ((positiveHomotopyGroup r n).map (supportStageToBounded h true U hU.1 hU.2 k) z) =
      (positiveHomotopyGroup r n).map (supportStageToBounded h false V hV.1 hV.2 k)
        (groupMap r n (C := supportStage h true U k) (D := supportStage h false V k)
          intervalAcyclicInclusion hJ z) := by
  let f := supportStageToBounded h true U hU.1 hU.2 k
  let g := supportStageToBounded h false V hV.1 hV.2 k
  let J : supportStage h true U k ⟶ supportStage h false V k :=
    normalizedExact intervalAcyclicInclusion hJ
  have hcomp : f.functor ⋙ a.functor = intervalAcyclicInclusion ⋙ g.functor := by
    rw [ha]
    rfl
  have he : normalizedExact (C := supportStage h true U k) (D := WaldhausenCat.of V)
      (f ≫ a).functor (f ≫ a).exactness =
      normalizedExact (C := supportStage h true U k) (D := WaldhausenCat.of V)
        (intervalAcyclicInclusion ⋙ g.functor)
        (SConstructionSpec.exactComposite hJ g.exactness) :=
    StrictExact.ext_functor (congrArg (· ⋙ SConstructionSpec.normalizeZeros V) hcomp)
  let Φ := positiveHomotopyGroup r n
  have hleft := positiveHomotopyGroup_map_normalized K laws (f ≫ a) r n
  have hright := groupMap_comp K laws r n
    (C := supportStage h true U k) (D := supportStage h false V k) (T := WaldhausenCat.of V)
    intervalAcyclicInclusion g.functor hJ g.exactness
  have hg := positiveHomotopyGroup_map_normalized K laws g r n
  have hh : Φ.map f ≫ Φ.map a = Φ.map J ≫ Φ.map g :=
    (Φ.map_comp f a).symm.trans (hleft.symm.trans ((congrArg (Φ.map) he).trans
      (hright.trans (congrArg (Φ.map J ≫ ·) hg))))
  exact ConcreteCategory.congr_hom hh z

private def intervalCycleFamily {a b : ℤ}
    (U : WaldhausenStructure (IntervalAcyclic i a b)) (W : WaldhausenStructure E)
    (Z : CycleFunctors i a b) (hu : ∀ t, IsExact U W (Z.cycle (cycleDegree a b t)))
    (r n : ℕ) (z : (positiveHomotopyGroup r (n + 1)).obj (WaldhausenCat.of U)) :
    ℤ →₀ additiveHomotopyGroup r n (WaldhausenCat.of W) := by
  let t (j : ℤ) := Additive.ofMul (cycleCoordinate U W Z hu r (n + 1) z j)
  refine Finsupp.ofSupportFinite t ((show (Set.Ioc a b).Finite from Set.finite_Ioc ..).subset ?_)
  intro j hj
  by_contra hj'
  apply hj
  change Additive.ofMul (cycleCoordinate U W Z hu r (n + 1) z j) = 0
  unfold cycleCoordinate
  rw [dite_eq_right (show ¬ (a < j ∧ j ≤ b) from hj')]
  rfl

omit [HasFiniteBiproducts E] in
private theorem intervalCycleFamily_index {a b : ℤ}
    (U : WaldhausenStructure (IntervalAcyclic i a b)) (W : WaldhausenStructure E)
    (Z : CycleFunctors i a b) (hu : ∀ t, IsExact U W (Z.cycle (cycleDegree a b t)))
    (r n : ℕ) (z : (positiveHomotopyGroup r (n + 1)).obj (WaldhausenCat.of U))
    (t : Fin (b - a).toNat) :
    (intervalCycleFamily U W Z hu r n z (cycleDegree a b t)).toMul =
      groupMap r (n + 1) (C := WaldhausenCat.of U) (D := WaldhausenCat.of W)
        (Z.cycle (cycleDegree a b t)) (hu t) z := by
  have ht : a < cycleDegree a b t ∧ cycleDegree a b t ≤ b := by
    have h := t.isLt
    unfold cycleDegree
    omega
  have he : cycleIndex ht = t := by
    apply Fin.ext
    change (cycleDegree a b t - a - 1).toNat = t.val
    unfold cycleDegree
    omega
  change cycleCoordinate U W Z hu r (n + 1) z (cycleDegree a b t) = _
  simp only [cycleCoordinate, dite_eq_left ht]
  congr

private theorem bounded_incidence_formula
    (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K) (h : Embedding D i)
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
    (U : WaldhausenStructure (BoundedAcyclic i))
    (hU : U.cofibrations = cofibrations D ∧ U.weakEquivalences = v)
    (V : WaldhausenStructure (Bounded i))
    (hV : V.cofibrations = cofibrations D ∧ V.weakEquivalences = v)
    (a : WaldhausenCat.of U ⟶ WaldhausenCat.of V) (ha : a.functor = boundedAcyclicInclusion)
    (hprod : SpectrumFamilyProduct K (WaldhausenCat.of W) 2)
    (k r n : ℕ)
    (Z : CycleFunctors i (lowerDegree k) (upperDegree k)) (hZ : Z.ExactData (D := D))
    (hu : ∀ t, IsExact (supportStage h true U k).waldhausen W
      (Z.cycle (cycleDegree (lowerDegree k) (upperDegree k) t)))
    (z : (positiveHomotopyGroup r (n + 1)).obj (supportStage h true U k)) :
    boundedTermHom K laws h W hW V hV r n
        (addGroupMap r n a (addGroupMap r n (supportStageToBounded h true U hU.1 hU.2 k)
          (Additive.ofMul z))) =
      cycleIncidence _ (intervalCycleFamily (supportStage h true U k).waldhausen W Z hu r n z) := by
  let S := supportStage h true U k
  let T := supportStage h false V k
  let f := supportStageToBounded h true U hU.1 hU.2 k
  let g := supportStageToBounded h false V hV.1 hV.2 k
  let Φ := positiveHomotopyGroup r (n + 1)
  obtain ⟨hJ, hformula⟩ := interval_inclusion_coordinate K laws h S.waldhausen ⟨rfl, rfl⟩
    T.waldhausen rfl rfl W hW hprod Z hZ hu
    (fun t => evaluation_waldhausenExact h T.waldhausen ⟨rfl, rfl⟩ W hW (termDegree t))
  let x := groupMap r (n + 1) (C := S) (D := T) intervalAcyclicInclusion hJ z
  have hmap : Φ.map a (Φ.map f z) = Φ.map g x :=
    supportStage_inclusion_map K laws h U hU V hV a ha k r (n + 1) hJ z
  apply Finsupp.ext
  intro j
  rw [boundedTermHom_apply, cycleIncidence_apply]
  change Additive.ofMul (termGroupMap h V hV W hW r (n + 1) j (Φ.map a (Φ.map f z))) =
    Additive.ofMul (cycleCoordinate S.waldhausen W Z hu r (n + 1) z j) +
      Additive.ofMul (cycleCoordinate S.waldhausen W Z hu r (n + 1) z (j + 1))
  rw [hmap, supportStage_termFormula K laws h W hW V hV k r (n + 1) j x]
  by_cases hj : lowerDegree k ≤ j ∧ j ≤ upperDegree k
  · have he := hformula r (n + 1) z (termIndex hj)
    change termGroupMap h T.waldhausen ⟨rfl, rfl⟩ W hW r (n + 1)
      (termDegree (termIndex hj)) x = _ at he
    rw [termDegree_termIndex] at he
    exact congrArg Additive.ofMul he
  · have he : j < lowerDegree k ∨ upperDegree k < j := by omega
    have hj₁ : ¬ (lowerDegree k < j ∧ j ≤ upperDegree k) := by omega
    have hj₂ : ¬ (lowerDegree k < j + 1 ∧ j + 1 ≤ upperDegree k) := by omega
    rw [supportStage_termOutside K laws h W hW V k r (n + 1) j x he]
    simp only [cycleCoordinate, dite_eq_right hj₁, dite_eq_right hj₂]
    exact (zero_add _).symm

omit [RelativeSModels] in
private theorem coefficient_change_incidence {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G ≃+ H) (x : ℤ →₀ G) :
    Finsupp.mapRange.addEquiv f (cycleIncidence G x) =
      cycleIncidence H (Finsupp.mapRange.addEquiv f x) := by
  ext j
  change f (cycleIncidence G x j) = cycleIncidence H (Finsupp.mapRange.addEquiv f x) j
  simp only [cycleIncidence_apply, map_add]
  rfl

end BoundedIncidence

section RelativeModelComparison

open TopologyModelSpec
open scoped Simplicial

private theorem chosenVertex_eq_of_relativeModels (M M' : RelativeSModels.{u}) (r : ℕ)
    (C : WaldhausenCat.{u}) :
    @chosenVertex.{u} M r C = @chosenVertex.{u} M' r C := by
  induction r generalizing C with
  | zero => rfl
  | succ r ih =>
    change @chosenVertex M r ((@sLevel M 0).obj C) = @chosenVertex M' r ((@sLevel M 0).obj C)
    exact ih _

/-- The chosen vertices agree in the canonical positive level spaces. -/
theorem iteratedBasepoint_eq_of_relativeModels (M M' : RelativeSModels.{u}) (r : ℕ)
    (C : WaldhausenCat.{u}) :
    @iteratedBasepoint.{u} M r C = @iteratedBasepoint.{u} M' r C :=
  congrArg vertex (chosenVertex_eq_of_relativeModels M M' r C)

private structure PointedRealization where
  space : WaldhausenCat.{u} ⥤ TopCat.{u}
  point : ∀ C, space.obj C
  map_point : ∀ {C D} (f : C ⟶ D), space.map f (point C) = point D

private theorem PointedRealization.ext {P Q : PointedRealization.{u}}
    (hs : P.space = Q.space) (hp : HEq P.point Q.point) : P = Q := by
  cases P
  cases Q
  cases hs
  cases eq_of_heq hp
  rfl

private def pointedRealization [RelativeSModels.{u}] (r : ℕ) : PointedRealization.{u} where
  space := iteratedRealization (r + 1)
  point := iteratedBasepoint (r + 1)
  map_point f := (iteratedBasedMap (r + 1) f).point

private theorem pointedRealization_eq_of_relativeModels (M M' : RelativeSModels.{u}) (r : ℕ) :
    @pointedRealization.{u} M r = @pointedRealization.{u} M' r := by
  exact PointedRealization.ext (P := @pointedRealization M r) (Q := @pointedRealization M' r)
    rfl (heq_of_eq (funext (iteratedBasepoint_eq_of_relativeModels M M' (r + 1))))

private abbrev PointedRealization.group (P : PointedRealization.{u}) (n : ℕ) (C : WaldhausenCat.{u}) :=
  Additive (PiSucc (n + 1) (P.point C))

private abbrev PointedRealization.groupMap (P : PointedRealization.{u}) (n : ℕ)
    {C D : WaldhausenCat.{u}} (f : C ⟶ D) : P.group n C →+ P.group n D :=
  (piSuccMap (n + 1) (⟨(P.space.map f).hom, P.map_point f⟩ : BasedMap (P.point C) (P.point D))).toAdditive

private def IncidenceAt (P : PointedRealization.{u}) (n : ℕ) {B U V : WaldhausenCat.{u}}
    (a : U ⟶ V) (q : ℤ → (V ⟶ B)) : Prop :=
  ∀ e : P.group n V ≃+ (ℤ →₀ P.group n B),
    (∀ x j, e x j = P.groupMap n (q j) x) →
    Function.Injective (P.groupMap n a) ∧
      (e.toAddMonoidHom.comp (P.groupMap n a)).range = (cycleIncidence (P.group n B)).range

private def PresentationAt (P : PointedRealization.{u}) (n : ℕ) {B U V : WaldhausenCat.{u}}
    (a : U ⟶ V) (q : ℤ → (V ⟶ B)) (s : B ⟶ V) : Prop :=
  ∃ e : P.group n V ≃+ (ℤ →₀ P.group n B),
    (∀ x j, e x j = P.groupMap n (q j) x) ∧
    Function.Injective (P.groupMap n a) ∧
    (e.toAddMonoidHom.comp (P.groupMap n a)).range = (cycleIncidence (P.group n B)).range ∧
    (∀ x, e (P.groupMap n s x) = Finsupp.single 0 x)

end RelativeModelComparison

section AssemblePresentation

open Waldhausen CycleSpec TopologyModelSpec
open Specs.C10Terms (ExactIsoModel SpectrumFamilyProduct)
open private identityExact from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum

variable [RelativeSModels.{u}]
  {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A] {i : E ⥤ A} [i.Additive]
  {D : ExactStructureData E}

private theorem bounded_incidence_range
    (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K) (h : Embedding D i)
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
    (U : WaldhausenStructure (BoundedAcyclic i))
    (hU : U.cofibrations = cofibrations D ∧ U.weakEquivalences = v)
    (V : WaldhausenStructure (Bounded i))
    (hV : V.cofibrations = cofibrations D ∧ V.weakEquivalences = v)
    (a : WaldhausenCat.of U ⟶ WaldhausenCat.of V) (ha : a.functor = boundedAcyclicInclusion)
    (hprod : SpectrumFamilyProduct K (WaldhausenCat.of W) 2) (r n : ℕ)
    (Z : ∀ k : ℕ, CycleFunctors i (lowerDegree k) (upperDegree k))
    (hZ : ∀ k, (Z k).ExactData (D := D))
    (hu : ∀ k t, IsExact (supportStage h true U k).waldhausen W
      ((Z k).cycle (cycleDegree (lowerDegree k) (upperDegree k) t)))
    (hb : ∀ k, Function.Bijective
      (fun z : (positiveHomotopyGroup r (n + 1)).obj (supportStage h true U k) =>
        fun t => groupMap r (n + 1) (C := supportStage h true U k) (D := WaldhausenCat.of W)
          ((Z k).cycle (cycleDegree (lowerDegree k) (upperDegree k) t)) (hu k t) z)) :
    Function.Injective (addGroupMap r n a) ∧
      ((boundedTermHom K laws h W hW V hV r n).comp (addGroupMap r n a)).range =
        (cycleIncidence (additiveHomotopyGroup r n (WaldhausenCat.of W))).range := by
  let G := additiveHomotopyGroup r n (WaldhausenCat.of W)
  let f k := addGroupMap r n (supportStageToBounded h true U hU.1 hU.2 k)
  let g := addGroupMap r n a
  let e := boundedTermHom K laws h W hW V hV r n
  let c k := intervalCycleFamily (supportStage h true U k).waldhausen W (Z k) (hu k) r n
  have hformula k z : e (g (f k (Additive.ofMul z))) = cycleIncidence G (c k z) :=
    bounded_incidence_formula K laws h W hW U hU V hV a ha hprod k r n (Z k) (hZ k) (hu k) z
  have hrepr (x : additiveHomotopyGroup r n (WaldhausenCat.of U)) :
      ∃ k z, f k (Additive.ofMul z) = x := by
    obtain ⟨k, z, hz⟩ := supportRealization_surjective h true U hU.1 hU.2 (r + 1) (n + 1) x.toMul
    exact ⟨k, z, congrArg Additive.ofMul hz⟩
  change Function.Injective g ∧ (e.comp g).range = (cycleIncidence G).range
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨k, z, hz⟩ := hrepr x
    have hz0 : c k z = 0 := (cycleIncidence_injective G) (by
      rw [← hformula k z, hz, hx, map_zero, map_zero])
    have hz1 : z = 1 := by
      apply (hb k).1
      funext t
      let H := groupMap r (n + 1) (C := supportStage h true U k) (D := WaldhausenCat.of W)
        ((Z k).cycle (cycleDegree (lowerDegree k) (upperDegree k) t)) (hu k t)
      have hh : (c k z (cycleDegree (lowerDegree k) (upperDegree k) t)).toMul = H z :=
        intervalCycleFamily_index (supportStage h true U k).waldhausen W (Z k) (hu k) r n z t
      exact hh.symm.trans ((congrArg (fun w : ℤ →₀ G =>
        (w (cycleDegree (lowerDegree k) (upperDegree k) t)).toMul) hz0).trans (map_one H.hom).symm)
    rw [← hz, hz1]
    exact map_zero (f k)
  · rintro y ⟨x, rfl⟩
    obtain ⟨k, z, hz⟩ := hrepr x
    exact ⟨c k z, (hformula k z).symm.trans (congrArg (fun w => e (g w)) hz)⟩
  · rintro y ⟨x, rfl⟩
    obtain ⟨k, hx⟩ := exists_support_window x
    obtain ⟨z, hz⟩ := (hb k).2 (fun t => (x (cycleDegree (lowerDegree k) (upperDegree k) t)).toMul)
    have hc : c k z = x := by
      apply Finsupp.ext
      intro j
      by_cases hj : lowerDegree k < j ∧ j ≤ upperDegree k
      · let t := cycleIndex hj
        have he : (c k z (cycleDegree (lowerDegree k) (upperDegree k) t)).toMul =
            (x (cycleDegree (lowerDegree k) (upperDegree k) t)).toMul :=
          (intervalCycleFamily_index (supportStage h true U k).waldhausen W (Z k) (hu k) r n z t).trans
            (congrFun hz t)
        dsimp only [t] at he
        rw [cycleDegree_cycleIndex] at he
        exact congrArg Additive.ofMul he
      · have hzero := Finsupp.notMem_support_iff.mp (fun hn => hj (hx j hn))
        change Additive.ofMul (cycleCoordinate (supportStage h true U k).waldhausen W
          (Z k) (hu k) r (n + 1) z j) = x j
        unfold cycleCoordinate
        rw [dite_eq_right hj, hzero]
        rfl
    exact ⟨f k (Additive.ofMul z), (hformula k z).trans (congrArg (cycleIncidence G) hc)⟩

private theorem bounded_degreeZero_formula
    (K : WaldhausenSpectrumStructure.{u}) (laws : StableSpectrumLaws K) (h : Embedding D i)
    (W : WaldhausenStructure E) (hW : ExactIsoModel D W)
    (V : WaldhausenStructure (Bounded i))
    (hV : V.cofibrations = cofibrations D ∧ V.weakEquivalences = v)
    (h₀ : IsExact W V (single i none 0 trivial)) (r n : ℕ)
    (e : additiveHomotopyGroup r n (WaldhausenCat.of V) ≃+
      (ℤ →₀ additiveHomotopyGroup r n (WaldhausenCat.of W)))
    (he : ∀ x j, e x j = Additive.ofMul (termGroupMap h V hV W hW r (n + 1) j x.toMul))
    (x : additiveHomotopyGroup r n (WaldhausenCat.of W)) :
    e (addGroupMap r n (normalizedExact (C := WaldhausenCat.of W) (D := WaldhausenCat.of V)
      (single i none 0 trivial) h₀) x) = Finsupp.single 0 x := by
  let B := WaldhausenCat.of W
  let C := WaldhausenCat.of V
  apply Finsupp.ext
  intro j
  rw [he]
  let F := single i none 0 trivial
  let G := evaluation i none false j
  let hG := evaluation_waldhausenExact h V hV W hW j
  let hFG := SConstructionSpec.exactComposite h₀ hG
  have hcomp := ConcreteCategory.congr_hom
    (groupMap_comp K laws r (n + 1) (C := B) (D := C) (T := B) F G h₀ hG) x.toMul
  change Additive.ofMul
      (termGroupMap h V hV W hW r (n + 1) j (groupMap r (n + 1) (C := B) (D := C) F h₀ x.toMul)) = _
  refine (congrArg Additive.ofMul hcomp).symm.trans ?_
  by_cases hj : j = 0
  · subst j
    have hIso : F ⋙ evaluation i none false 0 ≅ 𝟭 E :=
      HomologicalComplex.singleCompEvalIsoSelf E (.up ℤ) 0
    have hmap := (groupMap_iso K laws r (n + 1) (C := B) (D := B)
      hFG (identityExact W) hIso).trans (groupMap_id K laws r (n + 1) B)
    exact (congrArg Additive.ofMul (ConcreteCategory.congr_hom hmap x.toMul)).trans
      Finsupp.single_eq_same.symm
  · have hzero (X : E) : IsZero ((F ⋙ G).obj X) :=
      HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X j hj
    have hmap := groupMap_eq_one_of_isZero K laws (C := B) (D := B) (F ⋙ G) hFG
      hzero r (n + 1) x.toMul
    exact (congrArg Additive.ofMul hmap).trans (Finsupp.single_eq_of_ne hj).symm

omit [RelativeSModels] in
/-- The prescribed term evaluations identify the bounded homotopy groups
with finitely supported families. The acyclic inclusion has incidence range
in these coordinates, and single-degree placement is the corresponding insertion. -/
theorem boundedComplexHomotopyPresentation :
    Specs.C10BoundedHomotopy.BoundedComplexHomotopyPresentation.{u,u',v'} := by
  intro ht hc M E _ _ _ A _ _ D i h
  let := h.additive
  let := h.full
  let := h.faithful
  intro W hW U hU V hV a ha
  obtain ⟨M₀, K₀, W₀, V₀, laws₀, hW₀, hV₀, hprod, hterms⟩ := termHomotopyCoordinates ht h
  let model (p q : ℤ) := (supportInterval h true U p q).waldhausen
  obtain ⟨M₁, K₁, Z, laws₁, hZ, hprod₁, hcycles⟩ :=
    cycleHomotopyCoordinates (M := M₀) hc K₀ h W₀ hW₀ hprod model (fun _ _ => ⟨rfl, rfl⟩)
  have h₀ := single_isWaldhausenExact h 0 (window := none) trivial W hW.1 hW.2 V hV.1
  refine ⟨h₀, evaluation_waldhausenExact h V hV W hW, fun r n => ?_⟩
  have hStrict k : lowerDegree k < upperDegree k := by
    dsimp only [lowerDegree, upperDegree]
    omega
  choose hcu hcb using fun k => hcycles (lowerDegree k) (upperDegree k) (hStrict k) r (n + 1)
  have hinc := bounded_incidence_range K₁ laws₁ h W₀ hW₀ U hU V hV a ha
    (hprod₁ 2 (by decide)) r n (fun k => Z (lowerDegree k) (upperDegree k))
    (fun k => hZ _ _ (hStrict k)) hcu hcb
  let B₀ := WaldhausenCat.of W₀
  let B := WaldhausenCat.of W
  let C := WaldhausenCat.of V
  let q₀ (j : ℤ) : C ⟶ B₀ := normalizedExact (evaluation i none false j)
    (evaluation_waldhausenExact h V hV W₀ hW₀ j)
  let qW (j : ℤ) : C ⟶ B := normalizedExact (evaluation i none false j)
    (evaluation_waldhausenExact h V hV W hW j)
  let sW : B ⟶ C := normalizedExact (single i none 0 trivial) h₀
  change PresentationAt (@pointedRealization M r) n a qW sW
  rw [pointedRealization_eq_of_relativeModels M M₀ r]
  have hIncidence₁ : IncidenceAt (@pointedRealization M₁ r) n a q₀ := by
    intro e he
    have heq : e.toAddMonoidHom = boundedTermHom K₁ laws₁ h W₀ hW₀ V hV r n := by
      apply AddMonoidHom.ext
      intro x
      exact Finsupp.ext (he x)
    refine ⟨hinc.1, ?_⟩
    change (e.toAddMonoidHom.comp (@addGroupMap M₁ r n _ _ a)).range = _
    rw [heq]
    exact hinc.2
  have hIncidence₀ : IncidenceAt (@pointedRealization M₀ r) n a q₀ :=
    pointedRealization_eq_of_relativeModels M₁ M₀ r ▸ hIncidence₁
  let := M₀
  let K := K₀
  let laws := laws₀
  have hStage : StageTermBijective h W₀ hW₀ V r n := by
    intro k
    obtain ⟨_, hb⟩ := hterms (lowerDegree k) (upperDegree k) (hStrict k).le r (n + 1)
    exact stageTerm_bijective K laws h W₀ hW₀ _ (hV₀ _ _) _ ⟨rfl, rfl⟩ r (n + 1) hb
  let e₀ := boundedTermEquiv K laws h W₀ hW₀ V hV r n hStage
  obtain ⟨hInjective, hRange₀⟩ := hIncidence₀ e₀ (fun _ _ => rfl)
  change (e₀.toAddMonoidHom.comp (addGroupMap r n a)).range = (cycleIncidence _).range at hRange₀
  have hcof := hW₀.1.trans hW.1.symm
  have hweak := hW₀.2.trans hW.2.symm
  let hId := identity_exact_of_le W₀ W (le_of_eq hcof) (le_of_eq hweak)
  let f := groupMap r (n + 1) (C := B₀) (D := B) (𝟭 E) hId
  let q : additiveHomotopyGroup r n B₀ ≃+ additiveHomotopyGroup r n B :=
    AddEquiv.ofBijective f.hom.toAdditive (groupMap_identity_change_bijective K laws W₀ W hcof hweak r (n + 1))
  let Q := Finsupp.mapRange.addEquiv (ι := ℤ) q
  let e := e₀.trans Q
  have hCoord (x : additiveHomotopyGroup r n C) (j : ℤ) :
      e x j = Additive.ofMul (termGroupMap h V hV W hW r (n + 1) j x.toMul) := by
    change Additive.ofMul (f (termGroupMap h V hV W₀ hW₀ r (n + 1) j x.toMul)) = _
    exact congrArg Additive.ofMul (ConcreteCategory.congr_hom
      (groupMap_comp K laws r (n + 1) (C := C) (D := B₀) (T := B)
        (evaluation i none false j) (𝟭 E) (evaluation_waldhausenExact h V hV W₀ hW₀ j) hId).symm x.toMul)
  refine ⟨e, hCoord, hInjective, ?_, bounded_degreeZero_formula K laws h W hW V hV h₀ r n e hCoord⟩
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    have hx : e₀ (addGroupMap r n a x) ∈ (e₀.toAddMonoidHom.comp (addGroupMap r n a)).range :=
      ⟨x, rfl⟩
    rw [hRange₀] at hx
    obtain ⟨z, hz⟩ := hx
    exact ⟨Q z, (coefficient_change_incidence q z).symm.trans (congrArg Q hz)⟩
  · rintro y ⟨z, rfl⟩
    obtain ⟨z₀, rfl⟩ := Q.surjective z
    have hx : cycleIncidence _ z₀ ∈ (cycleIncidence (additiveHomotopyGroup r n B₀)).range := ⟨z₀, rfl⟩
    rw [← hRange₀] at hx
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, (congrArg Q hx).trans (coefficient_change_incidence q z₀)⟩

end AssemblePresentation

end

end KTheoryFoundations.BoundedComplexes

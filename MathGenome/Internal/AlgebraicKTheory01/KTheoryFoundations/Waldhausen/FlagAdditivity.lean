import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.FlagAdditivity
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.FlagFirstTail
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.ExactHomotopies
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedRealizationWhitehead
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Homotopy.HSpaces

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.Waldhausen

set_option backward.isDefEq.respectTransparency false

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact
local notation "BasedMap" => TopologyModelSpec.BasedMap

open FlagAdditivitySpec (familyProjection)
open RelativeCofibrationSpec (IsRelativeStructure pointwiseFamily SplitFlagData)

abbrev successiveInterval := @FlagAdditivitySpec.successiveInterval
abbrev successiveQuotients := @FlagAdditivitySpec.successiveQuotients
abbrev loopSum := @FlagAdditivitySpec.loopSum

open private family_pushout family_pushout_app from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

variable {C : Type u} [SmallCategory C]

theorem familyProjection_exact (W : WaldhausenStructure C) {n : ℕ}
    (V : WaldhausenStructure (Fin n → C)) (hV : pointwiseFamily W n V)
    (t : Fin n) : Exact V W (familyProjection C t) := by
  refine ⟨?_, fun {_ _} f hf => (hV.2.1 _ _ f).mp hf t,
    fun {_ _} f hf => (hV.2.2 _ _ f).mp hf t, ?_⟩
  · change IsZero (V.zero t)
    rw [hV.1]
    exact W.zeroIsZero
  · intro A B X P i f j k hi hp
    exact family_pushout_app ((hV.2.1 _ _ i).mp hi) hp t

theorem quotientFunctorExact : FlagAdditivitySpec.QuotientFunctorExact.{u} := by
  intro C _ W n U V hU hV
  have h (t : Fin n) := evalS_exact W n U hU (successiveInterval t)
  refine ⟨?_, fun {_ _} i hi => (hV.2.1 _ _ _).mpr (fun t => (h t).2.1 i hi),
    fun {_ _} f hf => (hV.2.2 _ _ _).mpr (fun t => (h t).2.2.1 f hf), ?_⟩
  · rw [FlagAdditivitySpec.successiveQuotients_zero W n U V hU hV]
    exact V.zeroIsZero
  · intro A B X P i f j k hi hp
    exact family_pushout (fun t => (h t).2.2.2 hi hp)

private def soleSummand {n : ℕ} (t : Fin n) :
    RelativeCofibrationSpec.summands (successiveInterval t) :=
  ⟨t, le_rfl, Nat.lt_succ_self _⟩

private theorem eq_soleSummand {n : ℕ} (t : Fin n)
    (j : RelativeCofibrationSpec.summands (successiveInterval t)) : j = soleSummand t := by
  apply Subtype.ext
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_lt_succ j.property.2) j.property.1

/-- The quotient of each split interval of length one is its single summand. -/
def splitFlagQuotientsIso (W : WaldhausenStructure C) {n : ℕ} {F : (Fin n → C) ⥤ S W n}
    (d : SplitFlagData W n F) : 𝟭 (Fin n → C) ≅ F ⋙ successiveQuotients W n := by
  let incl (X : Fin n → C) (t : Fin n) :
      X t ⟶ ((F ⋙ successiveQuotients W n).obj X) t :=
    d.ι X (successiveInterval t) (soleSummand t)
  let proj (X : Fin n → C) (t : Fin n) :
      ((F ⋙ successiveQuotients W n).obj X) t ⟶ X t :=
    (d.isColimit X (successiveInterval t)).desc
      (Cofan.mk (X t) fun j => eqToHom (congrArg (fun k => X k.val) (eq_soleSummand t j)))
  have fac (X : Fin n → C) (t : Fin n) : incl X t ≫ proj X t = 𝟙 (X t) := by
    exact (d.isColimit X (successiveInterval t)).fac _ ⟨soleSummand t⟩
  have fac' (X : Fin n → C) (t : Fin n) :
      proj X t ≫ incl X t = 𝟙 (((F ⋙ successiveQuotients W n).obj X) t) := by
    apply Cofan.IsColimit.hom_ext (d.isColimit X (successiveInterval t))
    intro j
    rw [eq_soleSummand t j]
    change incl X t ≫ proj X t ≫ incl X t = incl X t ≫ 𝟙 _
    rw [← Category.assoc, fac, Category.id_comp, Category.comp_id]
  refine NatIso.ofComponents (fun X => CategoryTheory.Pi.isoMk
    (fun t => ⟨incl X t, proj X t, fac X t, fac' X t⟩)) ?_
  intro X Y f
  funext t
  exact (d.naturality f (successiveInterval t) (soleSummand t)).symm

section Looping

open private weakEquivalence_of_homotopyInverse
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
variable {x : X} {y : Y}

/-- A homotopy keeping the chosen point fixed acts on the actual loops. -/
private def loopMapHomotopy {f g : BasedMap x y} (H : f.map.HomotopyRel g.map {x}) :
    (TopologyModelSpec.loopMap f).map.HomotopyRel (TopologyModelSpec.loopMap g).map
      {TopologyModelSpec.loopBasepoint x} := by
  let family (s : I × LoopSpace X x) : LoopSpace Y y :=
    { toContinuousMap := ⟨fun t => H (s.1, s.2 t), by fun_prop⟩
      source' := by
        change H (s.1, s.2 0) = y
        rw [s.2.source]
        exact (H.eq_fst s.1 (Set.mem_singleton x)).trans f.point
      target' := by
        change H (s.1, s.2 1) = y
        rw [s.2.target]
        exact (H.eq_fst s.1 (Set.mem_singleton x)).trans f.point }
  have hfamily : Continuous family := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun a : (I × LoopSpace X x) × I => H (a.1.1, a.1.2 a.2))
    fun_prop
  refine ⟨⟨⟨family, hfamily⟩, ?_, ?_⟩, ?_⟩
  · intro p
    ext t
    exact H.apply_zero _
  · intro p
    ext t
    exact H.apply_one _
  · intro t p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    ext s
    exact H.eq_fst t (Set.mem_singleton x)

private theorem loopComparison {q : BasedMap x y} {s : BasedMap y x}
    (h : FlagAdditivitySpec.IsBasedComparison q s) :
    FlagAdditivitySpec.IsBasedComparison (TopologyModelSpec.loopMap q)
      (TopologyModelSpec.loopMap s) := by
  obtain ⟨_, ⟨h₁⟩, ⟨h₂⟩⟩ := h
  let sq := P202Specs.Topology.PointedMap.comp s q
  let qs := P202Specs.Topology.PointedMap.comp q s
  have left : ContinuousMap.HomotopicRel
      ((TopologyModelSpec.loopMap s).map.comp (TopologyModelSpec.loopMap q).map)
      (ContinuousMap.id (LoopSpace X x)) {TopologyModelSpec.loopBasepoint x} :=
    ⟨loopMapHomotopy (f := sq) (g := P202Specs.Topology.PointedMap.id x) h₁⟩
  have right : ContinuousMap.HomotopicRel
      ((TopologyModelSpec.loopMap q).map.comp (TopologyModelSpec.loopMap s).map)
      (ContinuousMap.id (LoopSpace Y y)) {TopologyModelSpec.loopBasepoint y} :=
    ⟨loopMapHomotopy (f := qs) (g := P202Specs.Topology.PointedMap.id y) h₂⟩
  exact ⟨weakEquivalence_of_homotopyInverse _
    ⟨(TopologyModelSpec.loopMap s).map, left.homotopic, right.homotopic⟩, left, right⟩

/-- The unlooped comparison gives both based inverse homotopies after looping. -/
theorem loopedFlagAdditivity_of_realized (h : FlagAdditivitySpec.RealizedFlagAdditivity.{u}) :
    FlagAdditivitySpec.LoopedFlagAdditivity.{u} := by
  intro C _ W n U V hU hV hQ F hF d
  exact loopComparison (h W n U V hU hV hQ F hF d)

end Looping

section FiniteProducts

open scoped CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open TopologyModelSpec (realization kification compactlyGeneratedProduct)

private def simplicialPower (X : SSet.{u}) (n : ℕ) : SSet.{u} where
  obj k := Fin n → X.obj k
  map f := ↾fun x i => X.map f (x i)
  map_id k := by ext x i; simp
  map_comp f g := by ext x i; simp

private def simplicialPowerπ (X : SSet.{u}) {n : ℕ} (t : Fin n) :
    simplicialPower X n ⟶ X where
  app _ := ↾fun x => x t
  naturality _ _ _ := rfl

private def simplicialPowerZero (X : SSet.{u}) : simplicialPower X 0 ≅ Δ[0] :=
  (IsTerminal.ofUniqueHom (X := simplicialPower X 0)
    (fun Z => show NatTrans Z (simplicialPower X 0) from
      ⟨fun _ => ↾fun _ i => Fin.elim0 i, by
        intros
        ext x
        exact funext fun i => Fin.elim0 i⟩)
    (fun _ f => by
      ext k x
      exact funext fun i => Fin.elim0 i)).uniqueUpToIso SSet.stdSimplex.isTerminalObj₀

private def simplicialPowerSucc (X : SSet.{u}) (n : ℕ) :
    simplicialPower X (n + 1) ≅ X ⊗ simplicialPower X n where
  hom :=
    { app := fun _ => ↾fun f => (f 0, fun i => f i.succ)
      naturality := by intros; rfl }
  inv :=
    { app := fun _ => ↾fun p => Fin.cases p.1 p.2
      naturality := by
        intro a b f
        ext x
        funext i
        exact Fin.cases rfl (fun _ => rfl) i }
  hom_inv_id := by
    ext k x
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  inv_hom_id := by ext k x <;> rfl

private def kifiedFamilySucc (X : TopCat.{u}) {n : ℕ}
    (Y : TopCat.{u}) (e : Y ≃ₜ kification (TopCat.of (Fin n → X))) :
    compactlyGeneratedProduct X Y ≃ₜ kification (TopCat.of (Fin (n + 1) → X)) := by
  let A := compactlyGeneratedProduct X Y
  let B := kification (TopCat.of (Fin (n + 1) → X))
  have hA : Continuous (X := A) (Y := X × Y) (id : A → X × Y) :=
    (Topology.kificationContinuity A (TopCat.of (X × Y)) id).mp continuous_id
  have hB : Continuous (X := B) (Y := Fin (n + 1) → X) (id : B → Fin (n + 1) → X) :=
    (Topology.kificationContinuity B (TopCat.of (Fin (n + 1) → X)) id).mp continuous_id
  refine { toFun := fun p => Fin.cases p.1 (e p.2)
           invFun := fun f => (f 0, e.symm (fun i => f i.succ))
           left_inv := fun p => Prod.ext rfl (e.symm_apply_apply _)
           right_inv := fun f => funext (Fin.cases rfl (fun i => congrFun (e.apply_symm_apply _) i))
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · apply (Topology.kificationContinuity A (TopCat.of (Fin (n + 1) → X)) _).mpr
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_fst.comp hA
    · let E := kification (TopCat.of (Fin n → X))
      have he : Continuous (X := E) (Y := Fin n → X) (id : E → Fin n → X) :=
        (Topology.kificationContinuity E (TopCat.of (Fin n → X)) id).mp continuous_id
      exact (continuous_apply i).comp (he.comp (e.continuous.comp (continuous_snd.comp hA)))
  · apply (Topology.compactlyGeneratedProductContinuity B X Y _).mpr
    refine ⟨(continuous_apply _).comp hB, e.symm.continuous.comp ?_⟩
    apply (Topology.kificationContinuity B (TopCat.of (Fin n → X)) _).mpr
    exact continuous_pi (fun i => (continuous_apply i.succ).comp hB)

private theorem realizationPower (X : SSet.{u}) (n : ℕ) :
    ∃ e : realization.obj (simplicialPower X n) ≃ₜ
      kification (TopCat.of (Fin n → realization.obj X)),
      ∀ x i, e x i = realization.map (simplicialPowerπ X i) x := by
  induction n with
  | zero =>
    let e := TopCat.homeoOfIso (realization.mapIso (simplicialPowerZero X))
    let : Unique (realization.obj (simplicialPower X 0)) :=
      e.toEquiv.unique
    let : Unique (kification (TopCat.of (Fin 0 → realization.obj X))) :=
      inferInstanceAs (Unique (Fin 0 → realization.obj X))
    exact ⟨⟨Equiv.ofUnique _ _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩,
      fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨en, hn⟩ := ih
    obtain ⟨b, hb⟩ := Topology.realizationProduct X (simplicialPower X n)
    let a := realization.mapIso (simplicialPowerSucc X n)
    let e := (TopCat.homeoOfIso (a ≪≫ b)).trans (kifiedFamilySucc (realization.obj X) _ en)
    refine ⟨e, fun x i => ?_⟩
    cases i using Fin.cases with
    | zero =>
      change (b.hom (a.hom x)).1 = _
      rw [hb]
      have h : (simplicialPowerSucc X n).hom ≫ fst X (simplicialPower X n) =
          simplicialPowerπ X 0 := rfl
      rw [← h, CategoryTheory.Functor.map_comp]
      rfl
    | succ i =>
      change en (b.hom (a.hom x)).2 i = _
      rw [hb, hn]
      have h :
          (simplicialPowerSucc X n).hom ≫ snd X (simplicialPower X n) ≫
            simplicialPowerπ X i = simplicialPowerπ X i.succ := rfl
      rw [← h, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      rfl

private def assembleFamilyFlag (W : WaldhausenStructure C) {n m : ℕ}
    (V : WaldhausenStructure (Fin n → C)) (hV : pointwiseFamily W n V)
    (A : Fin n → S W m) : S V m := by
  let F : Ar m ⥤ (Fin n → C) := Functor.pi' (fun t => (A t).obj)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i
    rw [hV.1]
    exact funext fun t => (A t).property.1 i
  · intro i j k h l
    exact (hV.2.1 _ _ _).mpr (fun t => (A t).property.2.1 i j k h l)
  · intro i j k h l
    exact family_pushout (fun t => (A t).property.2.2 i j k h l)

private def assembleFamilyArrow (W : WaldhausenStructure C) {n m : ℕ}
    (V : WaldhausenStructure (Fin n → C)) (hV : pointwiseFamily W n V)
    {A B : Fin n → wS W m} (f : ∀ t, A t ⟶ B t) :
    (⟨assembleFamilyFlag W V hV (fun t => (A t).obj)⟩ : wS V m) ⟶
      ⟨assembleFamilyFlag W V hV (fun t => (B t).obj)⟩ where
  hom := ⟨{ app := fun p t => (f t).hom.hom.app p
            naturality := fun _ _ g => funext fun t => (f t).hom.hom.naturality g }⟩
  property p := (hV.2.2 _ _ _).mpr (fun t => (f t).property p)

private def assembleFamilyChain (W : WaldhausenStructure C) {n m : ℕ}
    (V : WaldhausenStructure (Fin n → C)) (hV : pointwiseFamily W n V)
    (A : Fin n → ComposableArrows (wS W m) m) :
    ComposableArrows (wS V m) m where
  obj i := ⟨assembleFamilyFlag W V hV (fun t => (A t).obj i |>.obj)⟩
  map f := assembleFamilyArrow W V hV (fun t => (A t).map f)
  map_id i := by
    apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p t
    change ((A t).map (𝟙 i)).hom.hom.app p = 𝟙 _
    rw [(A t).map_id]
    rfl
  map_comp f g := by
    apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p t
    exact congrArg (fun f => f.hom.hom.app p) ((A t).map_comp f g)

private abbrev diagNerve (W : WaldhausenStructure C) :=
  TopologyModelSpec.bisimplicialDiagonal.obj (doubleNerve W)

private def familyProjectedNerve (W : WaldhausenStructure C) {n : ℕ}
    (V : WaldhausenStructure (Fin n → C)) (hV : pointwiseFamily W n V)
    (i : Fin n) : diagNerve V ⟶ diagNerve W :=
  TopologyModelSpec.bisimplicialDiagonal.map
    (exactDoubleNerve V W (familyProjection C i) (familyProjection_exact W V hV i)
      (congrFun hV.1 i))

private def familyNerveIso (W : WaldhausenStructure C) {n : ℕ}
    (V : WaldhausenStructure (Fin n → C)) (hV : pointwiseFamily W n V) :
    diagNerve V ≅ simplicialPower (diagNerve W) n := by
  let T (k : SimplexCategoryᵒᵖ) :
      (diagNerve V).obj k ≅ (simplicialPower (diagNerve W) n).obj k :=
    equivEquivIso.toFun
      { toFun := fun A t => (familyProjectedNerve W V hV t).app k A
        invFun := assembleFamilyChain W V hV
        left_inv := by
          intro A
          rfl
        right_inv := by
          intro A
          rfl }
  refine NatIso.ofComponents T ?_
  intro a b f
  apply ConcreteCategory.hom_ext
  intro A
  funext t
  change (familyProjectedNerve W V hV t).app b ((diagNerve V).map f A) =
    (diagNerve W).map f ((familyProjectedNerve W V hV t).app a A)
  exact ConcreteCategory.congr_hom ((familyProjectedNerve W V hV t).naturality f) A

theorem realizationOfFamily : FlagAdditivitySpec.RealizationOfFamily.{u} := by
  intro C _ W n V hV
  obtain ⟨p, hp⟩ := realizationPower (diagNerve W) n
  let e := realization.mapIso (familyNerveIso W V hV)
  refine ⟨familyProjection_exact W V hV, fun t => congrFun hV.1 t,
    (TopCat.homeoOfIso e).trans p, ?_⟩
  intro x i
  change p (e.hom x) i = _
  rw [hp]
  have h : (familyNerveIso W V hV).hom ≫ simplicialPowerπ (diagNerve W) i =
      familyProjectedNerve W V hV i := by ext k z; rfl
  change (realization.map (simplicialPowerπ (diagNerve W) i))
      (realization.map (familyNerveIso W V hV).hom x) =
    realization.map (familyProjectedNerve W V hV i) x
  exact congrArg (fun f : realization.obj (diagNerve V) ⟶ realization.obj (diagNerve W) => f x)
    ((CategoryTheory.Functor.map_comp realization _ _).symm.trans (congrArg realization.map h))

open private continuous_toKificationOfCompact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models

private theorem continuous_intoKification {Z : Type u} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] (T : TopCat.{u}) (f : C(Z, T)) :
    Continuous[_, (kification T).str] f := by
  exact continuous_toKificationOfCompact T (CompHaus.of Z) f

theorem kSpaceOfFamily : FlagAdditivitySpec.KSpaceOfFamily.{u} := by
  intro C _ W n V hV
  obtain ⟨h, h₀, e, he⟩ := realizationOfFamily W n V hV
  let T := TopCat.of (Fin n → realizedS W)
  let P := TopCat.of (Fin n → KSpace W)
  let L := TopCat.of (KSpace V)
  let toFamily (p : KSpace V) (i : Fin n) :=
    (KMapStrict V W (familyProjection C i) (h i) (h₀ i)).map p
  have hto (p : KSpace V) (i : Fin n) (t : I) :
      toFamily p i t = e (p t) i := (he _ _).symm
  have he₀ : e (realizedBasepoint V) = fun _ => realizedBasepoint W := by
    funext i
    exact (he _ i).trans (SConstructionSpec.realizedMapStrict V W (familyProjection C i)
      (h i) (h₀ i)).point
  let fromFamily (p : Fin n → KSpace W) : KSpace V :=
    { toContinuousMap := ⟨fun t => e.symm (fun i => p i t), by
        apply e.symm.continuous.comp
        have hp : Continuous fun s : ULift.{u} I => fun i => p i s.down :=
          continuous_pi (fun i => (p i).continuous.comp continuous_uliftDown)
        exact (continuous_intoKification T ⟨_, hp⟩).comp continuous_uliftUp⟩
      source' := by
        change e.symm (fun i => p i 0) = realizedBasepoint V
        apply e.injective
        rw [e.apply_symm_apply, he₀]
        exact funext fun i => (p i).source
      target' := by
        change e.symm (fun i => p i 1) = realizedBasepoint V
        apply e.injective
        rw [e.apply_symm_apply, he₀]
        exact funext fun i => (p i).target }
  let E : kification L ≃ₜ kification P :=
    { toFun := toFamily
      invFun := fromFamily
      left_inv := fun p => by
        change fromFamily (toFamily p) = (p : KSpace V)
        let q : KSpace V := p
        apply Path.ext
        funext t
        change e.symm (fun i => toFamily q i t) = q t
        rw [show (fun i => toFamily q i t) = e (q t) from funext (fun i => hto q i t)]
        exact e.symm_apply_apply _
      right_inv := fun p => by
        funext i
        apply Path.ext
        funext t
        rw [hto]
        change e (e.symm (fun j => p j t)) i = p i t
        rw [e.apply_symm_apply]
      continuous_toFun := by
        apply (Topology.kificationContinuity (kification L) P _).mpr
        have hk : Continuous (X := kification L) (Y := L) (id : kification L → L) :=
          (Topology.kificationContinuity (kification L) L id).mp continuous_id
        exact continuous_pi fun i =>
          ((KMapStrict V W (familyProjection C i) (h i) (h₀ i)).map.continuous).comp hk
      continuous_invFun := by
        apply (Topology.kificationContinuity (kification P) L _).mpr
        apply continuous_from_compactlyGeneratedSpace
        intro S _ _ _ g hg₀
        apply Path.continuous_uncurry_iff.mp
        change Continuous (fun a : S × I => e.symm (fun i => g a.1 i a.2))
        apply e.symm.continuous.comp
        have hg : Continuous (X := S) (Y := P) (fun z => g z) :=
          ((Topology.kificationContinuity (kification P) P id).mp continuous_id).comp hg₀
        let f : C(S × I, T) := ⟨(fun a i => g a.1 i a.2), continuous_pi (fun i => by
          let gi : C(S, KSpace W) := ⟨fun z => g z i, (continuous_apply i).comp hg⟩
          exact Path.continuous_uncurry_iff.mpr gi.continuous)⟩
        exact continuous_intoKification T f }
  exact ⟨h, h₀, E, by intros; rfl⟩

end FiniteProducts

section EmptyFlags

open TopologyModelSpec (realization)
open private weakEquivalence_of_homotopyInverse
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private theorem zeroCategoryFlag_subsingleton (W : WaldhausenStructure C)
    (hz : ∀ X : C, X = W.zero) (n : ℕ) : Subsingleton (S W n) := by
  refine ⟨fun A B => ObjectProperty.FullSubcategory.ext (CategoryTheory.Functor.ext
    (fun p => (hz (A.obj.obj p)).trans (hz (B.obj.obj p)).symm) (fun p q f => ?_))⟩
  exact ((hz (A.obj.obj p)).symm ▸ W.zeroIsZero : IsZero (A.obj.obj p)).eq_of_src _ _

private theorem zeroCategoryWeakHom_subsingleton (W : WaldhausenStructure C)
    (hz : ∀ X : C, X = W.zero) {n : ℕ} (A B : wS W n) : Subsingleton (A ⟶ B) := by
  refine ⟨fun f g => ?_⟩
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  exact ((hz (A.obj.obj.obj p)).symm ▸ W.zeroIsZero : IsZero (A.obj.obj.obj p)).eq_of_src _ _

private theorem zeroCategoryNerve_subsingleton (W : WaldhausenStructure C)
    (hz : ∀ X : C, X = W.zero) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((diagNerve W).obj k) := by
  change Subsingleton (ComposableArrows (wS W k.unop.len) k.unop.len)
  have : Subsingleton (S W k.unop.len) := zeroCategoryFlag_subsingleton W hz _
  refine ⟨fun A B => CategoryTheory.Functor.ext (fun i => ?_) (fun i j f => ?_)⟩
  · rcases A.obj i with ⟨x⟩
    rcases B.obj i with ⟨y⟩
    exact congrArg WideSubcategory.mk (Subsingleton.elim x y)
  · exact (zeroCategoryWeakHom_subsingleton W hz _ _).elim _ _

@[instance_reducible] private def zeroCategoryRealization_unique (W : WaldhausenStructure C)
    (hz : ∀ X : C, X = W.zero) : Unique (realizedS W) := by
  let z (k : SimplexCategoryᵒᵖ) : (diagNerve W).obj k :=
    (CategoryTheory.Functor.const _).obj (⟨zeroFlag W _⟩ : wS W k.unop.len)
  letI (k : SimplexCategoryᵒᵖ) := zeroCategoryNerve_subsingleton W hz k
  let t : IsTerminal (diagNerve W) := IsTerminal.ofUniqueHom
    (fun _ => ⟨fun k => ↾fun _ => z k, by intros; ext; apply Subsingleton.elim⟩)
    (fun _ _ => by ext; apply Subsingleton.elim)
  exact (TopCat.homeoOfIso (realization.mapIso
    (t.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀))).toEquiv.unique

private theorem basedComparison_of_subsingleton {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [Subsingleton X] [Subsingleton Y]
    {x : X} {y : Y} (q : BasedMap x y) (s : BasedMap y x) :
    FlagAdditivitySpec.IsBasedComparison q s := by
  have l : ContinuousMap.HomotopicRel (s.map.comp q.map) (ContinuousMap.id X) {x} :=
    Subsingleton.elim (s.map.comp q.map) (ContinuousMap.id X) ▸
      ContinuousMap.HomotopicRel.refl _
  have r : ContinuousMap.HomotopicRel (q.map.comp s.map) (ContinuousMap.id Y) {y} :=
    Subsingleton.elim (q.map.comp s.map) (ContinuousMap.id Y) ▸
      ContinuousMap.HomotopicRel.refl _
  exact ⟨weakEquivalence_of_homotopyInverse _ ⟨s.map, l.homotopic, r.homotopic⟩, l, r⟩

/-- The empty flag comparison identifies two one-point realizations. -/
theorem realizedFlagAdditivity_zero (W : WaldhausenStructure C)
    (U : WaldhausenStructure (S W 0)) (V : WaldhausenStructure (Fin 0 → C))
    (hU : IsRelativeStructure W 0 U) (hV : pointwiseFamily W 0 V)
    (F : (Fin 0 → C) ⥤ S W 0) (hF : Exact V U F) :
    FlagAdditivitySpec.IsBasedComparison
      (SConstructionSpec.realizedMapStrict U V (successiveQuotients W 0)
        (quotientFunctorExact W 0 U V hU hV)
        (FlagAdditivitySpec.successiveQuotients_zero W 0 U V hU hV))
      (SConstructionSpec.realizedMapStrict V U (F ⋙ normalizeZeros U)
        (exactComposite hF (SConstructionSpec.normalize_isExact U)) (by
          change normalizedObj U (F.obj V.zero) = U.zero
          exact ite_eq_left hF.1)) := by
  let : Unique (realizedS U) := zeroCategoryRealization_unique U
    (fun X => (sZero_unique W X).trans hU.1.symm)
  let : Unique (realizedS V) := zeroCategoryRealization_unique V
    (fun X => funext fun t => Fin.elim0 t)
  exact basedComparison_of_subsingleton _ _

end EmptyFlags

section RealizedComparison

open scoped CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open TopologyModelSpec (bisimplicialDiagonal bisimplicialRealization realization IsWeakEquivalence)
open FlagFirstTailSpec (firstVertices tailVertices)
open private weak_comp weak_cancel_right weak_iso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private abbrev RealizesWeakly {X Y : SSet.{u}} (f : X ⟶ Y) :=
  IsWeakEquivalence (realization.map f).hom

private abbrev quotientNerveMap (W : WaldhausenStructure C) {n : ℕ}
    (U : WaldhausenStructure (S W n)) (V : WaldhausenStructure (Fin n → C))
    (hU : IsRelativeStructure W n U) (hV : pointwiseFamily W n V)
    (hQ : Exact U V (successiveQuotients W n)) :
    diagNerve U ⟶ diagNerve V :=
  bisimplicialDiagonal.map (exactDoubleNerve U V (successiveQuotients W n) hQ
    (FlagAdditivitySpec.successiveQuotients_zero W n U V hU hV))

/-- After arranging the coordinates as a first factor and a tail,
the consecutive evaluations are the first evaluation and the tail evaluations. -/
private theorem quotientNerveMap_succ (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W (n + 1))) (Q : WaldhausenStructure (S W 1))
    (T : WaldhausenStructure (S W n)) (V : WaldhausenStructure (Fin (n + 1) → C))
    (P : WaldhausenStructure (Fin n → C))
    (hU : IsRelativeStructure W (n + 1) U) (hQ : IsRelativeStructure W 1 Q)
    (hT : IsRelativeStructure W n T)
    (hV : pointwiseFamily W (n + 1) V) (hP : pointwiseFamily W n P)
    (hFirst : Exact U Q (firstFlagFunctor W n)) (hTail : Exact U T (tailFlagFunctor W n))
    (hOne : Exact Q W (evalOne W))
    (hQV : Exact U V (successiveQuotients W (n + 1)))
    (hQP : Exact T P (successiveQuotients W n)) :
    quotientNerveMap W U V hU hV hQV ≫ (familyNerveIso W V hV).hom ≫
      (simplicialPowerSucc (diagNerve W) n).hom =
    lift (firstFlagMap W n U Q hU hQ hFirst) (tailFlagMap W n U T hU hT hTail) ≫
      (evalOneMap W Q hQ hOne ⊗ₘ
        (quotientNerveMap W T P hT hP hQP ≫ (familyNerveIso W P hP).hom)) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  exact Prod.ext rfl (funext fun t => rfl)

/-- The map of diagonal nerves obtained from the actual sequence of successive
quotients realizes to a weak equivalence. -/
private theorem quotientNerveMap_weak (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W n)) (V : WaldhausenStructure (Fin n → C))
    (hU : IsRelativeStructure W n U) (hV : pointwiseFamily W n V)
    (hQ : Exact U V (successiveQuotients W n)) :
    RealizesWeakly (quotientNerveMap W U V hU hV hQ) := by
  induction n with
  | zero =>
    obtain ⟨F, hF, _⟩ := splitFlag_exact W 0 V U hV hU
    exact (realizedFlagAdditivity_zero W U V hU hV F hF).1
  | succ n ih =>
    let Q := sWaldhausen W 1
    let T := sWaldhausen W n
    let P := familyWaldhausen W (Fin n)
    have hQ' : IsRelativeStructure W 1 Q := ⟨rfl, rfl, rfl⟩
    have hT : IsRelativeStructure W n T := ⟨rfl, rfl, rfl⟩
    have hP : pointwiseFamily W n P := ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    have hQP := quotientFunctorExact W n T P hT hP
    obtain ⟨hFirst, hTail, hp⟩ := firstTailWeakEquivalence W n U Q T hU hQ' hT
    obtain ⟨hOne, ha⟩ := evalOneWeakEquivalence W Q hQ'
    have hb := weak_comp (ih T P hT hP hQP) (weak_iso (familyNerveIso W P hP))
    have hr := Topology.realizationWeakEquivalenceOfProduct (evalOneMap W Q hQ' hOne)
      (quotientNerveMap W T P hT hP hQP ≫ (familyNerveIso W P hP).hom) ha hb
    apply weak_cancel_right (weak_iso (familyNerveIso W V hV ≪≫ simplicialPowerSucc (diagNerve W) n))
    change RealizesWeakly (quotientNerveMap W U V hU hV hQ ≫
      (familyNerveIso W V hV).hom ≫ (simplicialPowerSucc (diagNerve W) n).hom)
    rw [quotientNerveMap_succ W n U Q T V P hU hQ' hT hV hP hFirst hTail hOne hQ hQP]
    exact weak_comp hp hr

private def identityIsoNormalize {D : Type u} [SmallCategory D] (V : WaldhausenStructure D) :
    𝟭 D ≅ normalizeZeros V :=
  NatIso.ofComponents (normalizationIso V) (fun f => by
    change f ≫ (normalizationIso V _).hom =
      (normalizationIso V _).hom ≫ (normalizationIso V _).inv ≫ f ≫ (normalizationIso V _).hom
    rw [Iso.hom_inv_id_assoc])

private abbrev zeroVertex (W : WaldhausenStructure C) : (diagNerve W) _⦋0⦌ :=
  CategoryTheory.nerveEquiv.symm (⟨zeroFlag W 0⟩ : wS W 0)

private theorem exactNerve_zeroVertex {D : Type u} [SmallCategory D]
    (W : WaldhausenStructure C) (V : WaldhausenStructure D) (F : C ⥤ D)
    (hF : Exact W V F) (zF : F.obj W.zero = V.zero) :
    (bisimplicialDiagonal.map (exactDoubleNerve W V F hF zF)).app _ (zeroVertex W) =
      zeroVertex V := by
  change (nerveMap (mapWeakSStrict W V F hF zF 0)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (⟨zeroFlag W 0⟩ : wS W 0)) =
    ComposableArrows.mk₀ (⟨zeroFlag V 0⟩ : wS V 0)
  rw [nerveMap_app_mk₀]
  exact congrArg (fun A : S V 0 => ComposableArrows.mk₀ (⟨A⟩ : wS V 0))
    (SConstructionSpec.strictMap_zeroFlag W V F hF zF 0)

private theorem realizedStrict_comp {D E : Type u} [SmallCategory D] [SmallCategory E]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {T : WaldhausenStructure E}
    {F : C ⥤ D} {G : D ⥤ E}
    (hF : Exact W V F) (hG : Exact V T G) (zF : F.obj W.zero = V.zero)
    (zG : G.obj V.zero = T.zero) :
    (SConstructionSpec.realizedMapStrict W T (F ⋙ G) (exactComposite hF hG)
      ((congrArg G.obj zF).trans zG)).map =
    (SConstructionSpec.realizedMapStrict V T G hG zG).map.comp
      (SConstructionSpec.realizedMapStrict W V F hF zF).map := by
  change (bisimplicialRealization.map (exactDoubleNerve W T _ _ _)).hom = _
  rw [exactDoubleNerve_comp hF hG zF zG, CategoryTheory.Functor.map_comp]
  rfl

private theorem realizedStrict_id (W : WaldhausenStructure C) :
    (SConstructionSpec.realizedMapStrict W W (𝟭 C) (exactIdentity W) rfl).map =
      ContinuousMap.id _ := by
  change (bisimplicialRealization.map (exactDoubleNerve W W (𝟭 C) (exactIdentity W) rfl)).hom = _
  rw [exactDoubleNerve_id, CategoryTheory.Functor.map_id]
  rfl

theorem realizedFlagAdditivity : FlagAdditivitySpec.RealizedFlagAdditivity.{u} := by
  intro C _ W n U V hU hV hQ F hF data
  let zQ := FlagAdditivitySpec.successiveQuotients_zero W n U V hU hV
  let G := F ⋙ normalizeZeros U
  have hG : Exact V U G := exactComposite hF (SConstructionSpec.normalize_isExact U)
  have zG : G.obj V.zero = U.zero := ite_eq_left hF.1
  let q := SConstructionSpec.realizedMapStrict U V (successiveQuotients W n) hQ zQ
  let s := SConstructionSpec.realizedMapStrict V U G hG zG
  change FlagAdditivitySpec.IsBasedComparison q s
  have e : G ⋙ successiveQuotients W n ≅ 𝟭 (Fin n → C) :=
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft F (identityIsoNormalize U).symm)
      (successiveQuotients W n)) ≪≫ (splitFlagQuotientsIso W data).symm
  have hr : (q.map.comp s.map).HomotopicRel (ContinuousMap.id _) {realizedBasepoint V} := by
    have h := realizedMapStrict_homotopic_of_iso (exactComposite hG hQ) (exactIdentity V)
      ((congrArg (successiveQuotients W n).obj zG).trans zQ) rfl e
    rw [realizedStrict_comp, realizedStrict_id] at h
    exact h
  have hw := quotientNerveMap_weak W n U V hU hV hQ
  refine ⟨hw, ?_, hr⟩
  exact Topology.realizedBasedRightInverse (quotientNerveMap W U V hU hV hQ)
    (zeroVertex U) (zeroVertex V) (exactNerve_zeroVertex U V _ hQ zQ) hw s hr

theorem loopedFlagAdditivity : FlagAdditivitySpec.LoopedFlagAdditivity.{u} :=
  loopedFlagAdditivity_of_realized realizedFlagAdditivity

end RealizedComparison

section FunctorAdditivity

open Classical
open TopologyModelSpec (kification realization bisimplicialDiagonal)
open RelativeCofibrationSpec (source middle quotient)
open private continuous_fromKification from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
open private compactlyGenerated_prod_of_compact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
open private realizationMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private abbrev compactKSpace (W : WaldhausenStructure C) : TopCat.{u} :=
  kification (TopCat.of (KSpace W))

private def fromKification (X : TopCat.{u}) : C(kification X, X) :=
  ⟨id, continuous_fromKification X⟩

private def kifiedMap {X Y : TopCat.{u}} (f : C(X, Y)) : C(kification X, kification Y) :=
  ⟨fun x => f x, (Topology.kificationContinuity (kification X) Y _).mpr
    (f.continuous.comp (fromKification X).continuous)⟩

private theorem intervalProdCompactlyGenerated (X : TopCat.{u})
    [CompactlyGeneratedSpace X] : CompactlyGeneratedSpace (I × X) := by
  let : CompactlyGeneratedSpace (X × ULift.{u} I) := compactlyGenerated_prod_of_compact
  let e : (I × X) ≃ₜ (X × ULift.{u} I) :=
    (Homeomorph.prodComm I X).trans ((Homeomorph.refl X).prodCongr Homeomorph.ulift.symm)
  exact uCompactlyGeneratedSpace_of_coinduced e.symm.continuous e.symm.isQuotientMap.eq_coinduced

private theorem basedHomotopic_precomp {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {y : Y} {f g : C(Y, Z)} (h : f.HomotopicRel g {y})
    (a : C(X, Y)) (ha : a x = y) :
    (f.comp a).HomotopicRel (g.comp a) {x} := by
  obtain ⟨H⟩ := h
  refine ⟨⟨H.toHomotopy.compContinuousMap a, ?_⟩⟩
  intro t z hz
  obtain rfl := Set.mem_singleton_iff.mp hz
  exact H.eq_fst t (Set.mem_singleton_iff.mpr ha)

private def concatLoops {Y : Type u} [TopologicalSpace Y] (y : Y) :
    C(LoopSpace Y y × LoopSpace Y y, LoopSpace Y y) :=
  ⟨fun p => p.1.trans p.2, Path.continuous_trans⟩

private theorem homotopic_loopSum {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {f f' g g' : C(X, LoopSpace Y y)}
    (hf : f.HomotopicRel f' {x}) (hg : g.HomotopicRel g' {x}) :
    ((concatLoops y).comp (f.prodMk g)).HomotopicRel
      ((concatLoops y).comp (f'.prodMk g')) {x} := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let P : (f.prodMk g).HomotopyRel (f'.prodMk g') {x} :=
    ⟨F.toHomotopy.prodMk G.toHomotopy,
      fun t z hz => Prod.ext (F.eq_fst t hz) (G.eq_fst t hz)⟩
  exact ⟨P.compContinuousMap _⟩

private theorem kMapStrict_homotopic_kMap {D : Type u} [SmallCategory D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {F : C ⥤ D}
    (hF : Exact W V F) (zF : F.obj W.zero = V.zero) :
    (KMapStrict W V F hF zF).map.HomotopicRel (KMap W V F hF).map {KBasepoint W} := by
  obtain ⟨H⟩ := realizedMapStrict_homotopic_of_iso hF
    (exactComposite hF (SConstructionSpec.normalize_isExact V)) zF (ite_eq_left hF.1)
    (Functor.isoWhiskerLeft F (identityIsoNormalize V))
  exact ⟨loopMapHomotopy H⟩

private theorem exactKMap_comp {D E : Type u} [SmallCategory D] [SmallCategory E]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {T : WaldhausenStructure E}
    {F : C ⥤ D} {G : D ⥤ E}
    (hF : Exact W V F) (hG : Exact V T G) :
    (KMap W T (F ⋙ G) (exactComposite hF hG)).map =
      (KMap V T G hG).map.comp (KMap W V F hF).map :=
  ContinuousMap.ext (KMap_comp hF hG)

private theorem loopMap_concat {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : BasedMap x y) (a b : LoopSpace X x) :
    (TopologyModelSpec.loopMap f).map (a.trans b) =
      ((TopologyModelSpec.loopMap f).map a).trans ((TopologyModelSpec.loopMap f).map b) := by
  apply Path.ext
  funext t
  change f.map ((a.trans b) t) =
    (((TopologyModelSpec.loopMap f).map a).trans ((TopologyModelSpec.loopMap f).map b)) t
  simp only [Path.trans_apply]
  split_ifs <;> rfl

private abbrev zeroFunctor (W : WaldhausenStructure C) : C ⥤ C :=
  (Functor.const C).obj W.zero

private theorem zeroFunctor_exact (W : WaldhausenStructure C) : Exact W W (zeroFunctor W) :=
  ⟨W.zeroIsZero, fun {_ _} _ _ => W.cofibrations.id_mem _, fun {_ _} _ _ =>
    W.weakEquivalences.id_mem _, fun {_ _ _ _ _ _ _ _} _h _sq => IsPushout.of_id_fst⟩

/-- Put an object into one coordinate of a family and use zero in every other coordinate. -/
private def includeFamily (W : WaldhausenStructure C) {n : ℕ} (i : Fin n) :
    C ⥤ (Fin n → C) :=
  Functor.pi' fun j => if j = i then 𝟭 C else zeroFunctor W

private theorem includeFamily_eval (W : WaldhausenStructure C) {n : ℕ} (i j : Fin n) :
    includeFamily W i ⋙ familyProjection C j = if j = i then 𝟭 C else zeroFunctor W := rfl

private theorem includeFamily_exact (W : WaldhausenStructure C) {n : ℕ}
    (P : WaldhausenStructure (Fin n → C)) (hP : pointwiseFamily W n P)
    (i : Fin n) : Exact W P (includeFamily W i) := by
  have h (j : Fin n) : Exact W W (includeFamily W i ⋙ familyProjection C j) := by
    rw [includeFamily_eval]
    split
    · exact exactIdentity W
    · exact zeroFunctor_exact W
  refine ⟨?_, fun _ _ f hf => (hP.2.1 _ _ _).mpr (fun j => (h j).2.1 f hf),
    fun _ _ f hf => (hP.2.2 _ _ _).mpr (fun j => (h j).2.2.1 f hf), ?_⟩
  · have z : (includeFamily W i).obj W.zero = P.zero := by
      rw [hP.1]
      funext j
      change ((includeFamily W i ⋙ familyProjection C j).obj W.zero) = W.zero
      rw [includeFamily_eval]
      split <;> rfl
    exact z.symm ▸ P.zeroIsZero
  · intro A B X Y f g h₁ h₂ hf hp
    exact family_pushout fun j => (h j).2.2.2 hf hp

private theorem includeFamily_zero (W : WaldhausenStructure C) {n : ℕ}
    (P : WaldhausenStructure (Fin n → C)) (hP : pointwiseFamily W n P) (i : Fin n) :
    (includeFamily W i).obj W.zero = P.zero := by
  rw [hP.1]
  funext j
  change ((includeFamily W i ⋙ familyProjection C j).obj W.zero) = W.zero
  rw [includeFamily_eval]
  split <;> rfl

private abbrev splitMiddle (W : WaldhausenStructure C) (F : (Fin 2 → C) ⥤ S W 2) :
    (Fin 2 → C) ⥤ C := F ⋙ middle W

private def binarySummand (t : Fin 2) :
    RelativeCofibrationSpec.summands (row (2 : Fin 3)) := ⟨t, Nat.zero_le _, t.isLt⟩

private theorem includeFamily_obj_self (W : WaldhausenStructure C) {n : ℕ} (i : Fin n) (X : C) :
    (includeFamily W i).obj X i = X := by
  change (includeFamily W i ⋙ familyProjection C i).obj X = X
  rw [includeFamily_eval, ite_eq_left rfl]
  rfl

private theorem includeFamily_obj_other (W : WaldhausenStructure C) {n : ℕ} (i j : Fin n)
    (h : j ≠ i) (X : C) : (includeFamily W i).obj X j = W.zero := by
  change (includeFamily W i ⋙ familyProjection C j).obj X = W.zero
  rw [includeFamily_eval, ite_eq_right h]
  rfl

/-- The single nonzero input is a coproduct unit for the split middle-term functor. -/
private def splitMiddle_unitIso (W : WaldhausenStructure C) {F : (Fin 2 → C) ⥤ S W 2}
    (data : SplitFlagData W 2 F) (i : Fin 2) :
    𝟭 C ≅ includeFamily W i ⋙ splitMiddle W F := by
  let B := includeFamily W i
  let r := row (2 : Fin 3)
  let t := binarySummand i
  let Y := includeFamily W i ⋙ splitMiddle W F
  let e (X : C) := includeFamily_obj_self W i X
  let inj (X : C) : X ⟶ Y.obj X := eqToHom (e X).symm ≫ data.ι (B.obj X) r t
  let components (X : C) (j : RelativeCofibrationSpec.summands r) : B.obj X j.val ⟶ X :=
    if h : j.val = i then eqToHom (h ▸ e X)
      else eqToHom (includeFamily_obj_other W i j.val h X) ≫ W.zeroIsZero.to_ X
  let proj (X : C) : Y.obj X ⟶ X :=
    (data.isColimit (B.obj X) r).desc (Cofan.mk (X : C) (components X))
  have desc (X : C) (j : RelativeCofibrationSpec.summands r) :
      data.ι (B.obj X) r j ≫ proj X = components X j :=
    (data.isColimit (B.obj X) r).fac _ ⟨j⟩
  have hcomponent (X : C) : components X t = eqToHom (e X) :=
    dite_eq_left rfl
  have left (X : C) : inj X ≫ proj X = 𝟙 X := by
    dsimp only [inj]
    rw [Category.assoc, desc, hcomponent, eqToHom_trans, eqToHom_refl]
  have right (X : C) : proj X ≫ inj X = 𝟙 (Y.obj X) := by
    apply Cofan.IsColimit.hom_ext (data.isColimit (B.obj X) r)
    intro j
    by_cases h : j.val = i
    · have hj : j = t := Subtype.ext h
      subst j
      change data.ι (B.obj X) r t ≫ proj X ≫ inj X = data.ι (B.obj X) r t ≫ 𝟙 _
      rw [← Category.assoc, desc, hcomponent]
      dsimp only [inj]
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
    · exact ((includeFamily_obj_other W i j.val h X).symm ▸ W.zeroIsZero :
        IsZero (B.obj X j.val)).eq_of_src _ _
  refine NatIso.ofComponents (fun X => ⟨inj X, proj X, left X, right X⟩) ?_
  intro X Z f
  change f ≫ inj Z = inj X ≫ (splitMiddle W F).map (B.map f)
  dsimp only [inj]
  rw [Category.assoc, data.naturality]
  have h : (includeFamily W i ⋙ familyProjection C i) = 𝟭 C := by
    rw [includeFamily_eval, ite_eq_left rfl]
  change f ≫ eqToHom (e Z).symm ≫ data.ι (B.obj Z) r t =
    eqToHom (e X).symm ≫ (B.map f) i ≫ data.ι (B.obj Z) r t
  have hm : (B.map f) i = eqToHom (e X) ≫ f ≫ eqToHom (e Z).symm :=
    CategoryTheory.Functor.congr_hom h f
  simp only [hm, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem kMapStrict_constZero (W : WaldhausenStructure C) (p : KSpace W) :
    (KMapStrict W W (zeroFunctor W) (zeroFunctor_exact W) rfl).map p = KBasepoint W := by
  let f := bisimplicialDiagonal.map (exactDoubleNerve W W (zeroFunctor W) (zeroFunctor_exact W) rfl)
  have h : f = SSet.const (zeroVertex W) := rfl
  apply Path.ext
  funext t
  change realization.map f (p t) = realizedBasepoint W
  rw [h]
  exact realizationMap_const (zeroVertex W) (p t)

private theorem kMapStrict_congr {D : Type u} [SmallCategory D]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {F G : C ⥤ D}
    (h : F = G) (hF : Exact W V F) (hG : Exact W V G)
    (zF : F.obj W.zero = V.zero) (zG : G.obj W.zero = V.zero) :
    KMapStrict W V F hF zF = KMapStrict W V G hG zG := by
  subst G
  rfl

private theorem includeFamily_KMap_proj (W : WaldhausenStructure C) {n : ℕ}
    (P : WaldhausenStructure (Fin n → C)) (hP : pointwiseFamily W n P)
    (i j : Fin n) (p : KSpace W)
    (h : Exact P W (familyProjection C j)) (z : (familyProjection C j).obj P.zero = W.zero) :
    (KMapStrict P W (familyProjection C j) h z).map
      ((KMapStrict W P (includeFamily W i) (includeFamily_exact W P hP i)
        (includeFamily_zero W P hP i)).map p) = if j = i then p else KBasepoint W := by
  rw [← KMapStrict_comp]
  by_cases hji : j = i
  · rw [ite_eq_left hji, kMapStrict_congr ((includeFamily_eval W i j).trans (ite_eq_left hji))
      _ (exactIdentity W) _ rfl]
    exact KMapStrict_id W _ p
  · rw [ite_eq_right hji, kMapStrict_congr ((includeFamily_eval W i j).trans (ite_eq_right hji))
      _ (zeroFunctor_exact W) _ rfl]
    exact kMapStrict_constZero W p

private theorem splitMiddle_KMap_unit (W : WaldhausenStructure C)
    (P : WaldhausenStructure (Fin 2 → C)) (hP : pointwiseFamily W 2 P)
    (F : (Fin 2 → C) ⥤ S W 2) (d : SplitFlagData W 2 F)
    (hM : Exact P W (splitMiddle W F)) (i : Fin 2) :
    ((KMap P W (splitMiddle W F) hM).map.comp
      (KMapStrict W P (includeFamily W i) (includeFamily_exact W P hP i)
        (includeFamily_zero W P hP i)).map).HomotopicRel
      (ContinuousMap.id _) {KBasepoint W} := by
  let hI := includeFamily_exact W P hP i
  let zI := includeFamily_zero W P hP i
  refine (kMapStrict_homotopic_kMap hI zI).comp_continuousMap
    (KMap P W (splitMiddle W F) hM).map |>.trans ?_
  rw [← exactKMap_comp]
  exact (kMap_homotopic_of_iso (exactComposite hI hM) (exactIdentity W)
    (splitMiddle_unitIso W d i).symm).trans (KMap_id W _)

/-- Reparametrize the two coordinates of a family of loops into complementary
halves. The split middle term then applies the two coproduct units. -/
private theorem splitMiddle_KMap_sum (W : WaldhausenStructure C)
    (P : WaldhausenStructure (Fin 2 → C)) (hP : pointwiseFamily W 2 P)
    (F : (Fin 2 → C) ⥤ S W 2) (d : SplitFlagData W 2 F) (hM : Exact P W (splitMiddle W F)) :
    let a := fromKification (TopCat.of (KSpace P))
    let p (i : Fin 2) := ((KMapStrict P W (familyProjection C i)
      (familyProjection_exact W P hP i) (congrFun hP.1 i)).map).comp a
    ((KMap P W (splitMiddle W F) hM).map.comp a).HomotopicRel
      ((loopSum W).comp ((p 0).prodMk (p 1))) {KBasepoint P} := by
  obtain ⟨h, z, e, he⟩ := kSpaceOfFamily W 2 P hP
  let L := TopCat.of (KSpace P)
  let X := compactKSpace P
  let T := TopCat.of (Fin 2 → KSpace W)
  let Z := TopCat.of (I × X)
  let inc := fromKification L
  let q (i : Fin 2) := KMapStrict P W (familyProjection C i) (h i) (z i)
  let p (i : Fin 2) := (q i).map.comp inc
  let a (i : Fin 2) := KMapStrict W P (includeFamily W i) (includeFamily_exact W P hP i)
    (includeFamily_zero W P hP i)
  let b := (KMap P W (splitMiddle W F) hM).map
  have hp (i : Fin 2) : p i (KBasepoint P) = KBasepoint W := (q i).point
  let delayed (v : Z) (i : Fin 2) : KSpace W :=
    Fin.cases (Path.delayReflRight v.1 (p 0 v.2))
      (fun _ => Path.delayReflLeft v.1 (p 1 v.2)) i
  have hdelayed : Continuous (Y := T) delayed := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact Path.continuous_delayReflRight.comp
        (continuous_fst.prodMk ((p 0).continuous.comp continuous_snd))
    · exact Path.continuous_delayReflLeft.comp
        (continuous_fst.prodMk ((p 1).continuous.comp continuous_snd))
  let : CompactlyGeneratedSpace Z := intervalProdCompactlyGenerated X
  let H : C(Z, X) := (⟨e.symm, e.symm.continuous⟩ : C(kification T, X)).comp
    ⟨delayed, (Topology.kificationContinuity Z T delayed).mpr hdelayed⟩
  have hend (u : X) : H (1,u) = u := by
    apply e.injective
    change e (e.symm (delayed (1,u))) = e u
    rw [e.apply_symm_apply]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · change Path.delayReflRight 1 (q 0 |>.map u) = e u 0
      rw [Path.delayReflRight_one]
      exact (he u 0).symm
    · change Path.delayReflLeft 1 (q 1 |>.map u) = e u j.succ
      have hj : j.succ = (1 : Fin 2) := Fin.ext (congrArg (fun k : Fin 1 => k.val + 1)
        (Subsingleton.elim j 0))
      rw [Path.delayReflLeft_one, hj]
      exact (he u 1).symm
  have hbase (θ : I) : H (θ, KBasepoint P) = KBasepoint P := by
    apply e.injective
    change e (e.symm (delayed (θ, KBasepoint P))) = e (KBasepoint P)
    rw [e.apply_symm_apply]
    funext j
    rw [he (KBasepoint P) j, (q j).point]
    refine Fin.cases ?_ (fun _ => ?_) j
    · change Path.delayReflRight θ (p 0 (KBasepoint P)) = _
      rw [hp 0]
      rfl
    · change Path.delayReflLeft θ (p 1 (KBasepoint P)) = _
      rw [hp 1]
      rfl
  have hstart (u : X) :
      H (0,u) = ((a 0).map (p 0 u)).trans ((a 1).map (p 1 u)) := by
    apply e.injective
    change e (e.symm (delayed (0,u))) = e (((a 0).map (p 0 u)).trans ((a 1).map (p 1 u)))
    rw [e.apply_symm_apply]
    funext j
    rw [he]
    change delayed (0,u) j =
      (q j).map (((a 0).map (p 0 u)).trans ((a 1).map (p 1 u)))
    have hh i := includeFamily_KMap_proj W P hP i j (p i u) (h j) (z j)
    change ∀ i, (q j).map ((a i).map (p i u)) = _ at hh
    rw [show (q j).map _ = ((q j).map ((a 0).map (p 0 u))).trans
      ((q j).map ((a 1).map (p 1 u))) from loopMap_concat _ _ _]
    rw [hh 0, hh 1]
    fin_cases j
    · simp [delayed, Path.delayReflRight_zero, SConstructionSpec.KBasepoint]
    · simp [delayed, Path.delayReflLeft_zero, SConstructionSpec.KBasepoint]
      rfl
  let unitMap (i : Fin 2) : C(X, KSpace W) := (b.comp (a i).map).comp (p i)
  let separated := (loopSum W).comp ((unitMap 0).prodMk (unitMap 1))
  have hsep : separated.HomotopicRel (b.comp inc) {KBasepoint P} := by
    refine ⟨⟨⟨(b.comp inc).comp H, ?_, ?_⟩, ?_⟩⟩
    · intro u
      change b (H (0,u)) =
        (b ((a 0).map (p 0 u))).trans (b ((a 1).map (p 1 u)))
      rw [hstart]
      exact loopMap_concat _ _ _
    · intro u
      exact congrArg (b.comp inc) (hend u)
    · intro θ x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      change b (H (θ, KBasepoint P)) = separated (KBasepoint P)
      rw [hbase]
      change b (KBasepoint P) =
        (b ((a 0).map (p 0 (KBasepoint P)))).trans (b ((a 1).map (p 1 (KBasepoint P))))
      rw [hp 0, hp 1, (a 0).point, (a 1).point]
      have hz := (KMap P W (splitMiddle W F) hM).point
      change b (KBasepoint P) = KBasepoint W at hz
      rw [hz]
      exact Path.refl_trans_refl.symm
  have unit (i : Fin 2) : (unitMap i).HomotopicRel (p i) {KBasepoint P} := by
    simpa only [unitMap, ContinuousMap.id_comp] using
      basedHomotopic_precomp (splitMiddle_KMap_unit W P hP F d hM i) (p i) (hp i)
  exact hsep.symm.trans (homotopic_loopSum (unit 0) (unit 1))

/-- Additivity uses the actual functors represented by the exact sequence.
The sum is loop concatenation in the compactly generated K-space. -/
theorem exactFunctorAdditivity : FlagAdditivitySpec.ExactFunctorAdditivity.{u} := by
  intro C D _ _ W V F₁ F₂ F₃ i p hs
  let U := sWaldhausen V 2
  let P := familyWaldhausen V (Fin 2)
  have hU : IsRelativeStructure V 2 U := ⟨rfl, rfl, rfl⟩
  have hP : pointwiseFamily V 2 P := ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  obtain ⟨H, ⟨e₁, e₂, e₃, _, _⟩, hH⟩ :=
    (exactSequence_iff W V U hU i p).mp hs
  obtain ⟨S, hS, ⟨data⟩⟩ := splitFlag_exact V 2 P U hP hU
  let Q := successiveQuotients V 2
  let M := middle V
  have hQ : Exact U P Q := quotientFunctorExact V 2 U P hU hP
  have zQ : Q.obj U.zero = P.zero := FlagAdditivitySpec.successiveQuotients_zero V 2 U P hU hP
  have hM : Exact U V M := evalS_exact V 2 U hU (row 2)
  have hSM : Exact P V (splitMiddle V S) := exactComposite hS hM
  let kH := KMap W U H hH
  let kM := KMap U V M hM
  let kQ := KMap U P Q hQ
  let kS := KMap P U S hS
  let kSM := KMap P V (splitMiddle V S) hSM
  let kR := kQ.map.comp kH.map
  have hR : kR (KBasepoint W) = KBasepoint P :=
    (congrArg kQ.map kH.point).trans kQ.point
  let f₁ := KMap W V F₁.val F₁.property
  let f₂ := KMap W V F₂.val F₂.property
  let f₃ := KMap W V F₃.val F₃.property
  have hmid : f₂.map.HomotopicRel (kM.map.comp kH.map) {KBasepoint W} := by
    have h := kMap_homotopic_of_iso F₂.property (exactComposite hH hM) e₂
    rw [exactKMap_comp] at h
    exact h
  have hleft : (kS.map.comp kQ.map).HomotopicRel (ContinuousMap.id _) {KBasepoint U} :=
    ((kMapStrict_homotopic_kMap hQ zQ).comp_continuousMap kS.map).symm.trans
      (loopedFlagAdditivity V 2 U P hU hP hQ S hS data).2.1
  have hsplit : f₂.map.HomotopicRel (kSM.map.comp kR) {KBasepoint W} := by
    have hr := basedHomotopic_precomp (hleft.comp_continuousMap kM.map) kH.map kH.point
    have he : kSM.map = kM.map.comp kS.map := exactKMap_comp hS hM
    rw [he]
    exact hmid.trans (by
      simpa only [ContinuousMap.comp_id, ContinuousMap.comp_assoc, kR] using hr.symm)
  let proj (j : Fin 2) := familyProjection D j
  let hp (j : Fin 2) := familyProjection_exact V P hP j
  let zp (j : Fin 2) : (proj j).obj P.zero = V.zero := congrFun hP.1 j
  let kp (j : Fin 2) := KMapStrict P V (proj j) (hp j) (zp j)
  have hproj {G : C ⥤ D} (hG : Exact W V G) (j : Fin 2)
      (e : G ≅ H ⋙ (Q ⋙ proj j)) :
      ((kp j).map.comp kR).HomotopicRel (KMap W V G hG).map {KBasepoint W} := by
    have h₁ := basedHomotopic_precomp (kMapStrict_homotopic_kMap (hp j) (zp j)) kR hR
    have h₂ := kMap_homotopic_of_iso (exactComposite hH (exactComposite hQ (hp j))) hG e.symm
    rw [exactKMap_comp hH (exactComposite hQ (hp j)), exactKMap_comp hQ (hp j)] at h₂
    exact h₁.trans h₂
  have hfirst : ((kp 0).map.comp kR).HomotopicRel f₁.map {KBasepoint W} :=
    hproj F₁.property 0 e₁
  have hlast : ((kp 1).map.comp kR).HomotopicRel f₃.map {KBasepoint W} :=
    hproj F₃.property 1 e₃
  let incW := fromKification (TopCat.of (KSpace W))
  let incP := fromKification (TopCat.of (KSpace P))
  let kr := kifiedMap (X := TopCat.of (KSpace W)) (Y := TopCat.of (KSpace P)) kR
  have hkr : kr (KBasepoint W) = KBasepoint P := hR
  have ha := basedHomotopic_precomp hsplit incW rfl
  have hb := basedHomotopic_precomp (splitMiddle_KMap_sum V P hP S data hSM) kr hkr
  have hc₁ := basedHomotopic_precomp hfirst incW rfl
  have hc₃ := basedHomotopic_precomp hlast incW rfl
  have hc := homotopic_loopSum hc₁ hc₃
  have h :
      (f₂.map.comp incW).HomotopicRel
        ((loopSum V).comp ((f₁.map.comp incW).prodMk (f₃.map.comp incW))) {KBasepoint W} :=
    ha.trans (hb.trans hc)
  obtain ⟨homotopy⟩ := h
  let Z := TopCat.of (I × compactKSpace W)
  let Y := TopCat.of (KSpace V)
  let : CompactlyGeneratedSpace Z := intervalProdCompactlyGenerated (compactKSpace W)
  let liftHomotopy : C(Z, kification Y) :=
    ⟨homotopy, (Topology.kificationContinuity Z Y _).mpr homotopy.continuous⟩
  exact ⟨liftHomotopy, homotopy.apply_zero, homotopy.apply_one,
    fun t => (homotopy.eq_fst t (Set.mem_singleton _)).trans f₂.point⟩

/-- Compact parameter spaces give the same additivity homotopy in the original
compact-open mapping spaces. In particular this applies to the cube models for
the induced homotopy-group maps. -/
theorem exactFunctorAdditivity_onCompactParameters
    {D T : Type u} [SmallCategory D] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    {F₁ F₂ F₃ : _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor W V}
    (i : F₁.val ⟶ F₂.val) (p : F₂.val ⟶ F₃.val)
    (hs : _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence W V i p)
    {t₀ : T} (a : C(T, KSpace W)) (ha : a t₀ = KBasepoint W) :
    let f₁ := (KMap W V F₁.val F₁.property).map
    let f₂ := (KMap W V F₂.val F₂.property).map
    let f₃ := (KMap W V F₃.val F₃.property).map
    (f₂.comp a).HomotopicRel
      ((loopSum V).comp ((f₁.comp a).prodMk (f₃.comp a))) {t₀} := by
  obtain ⟨H, h₀, h₁, hfix⟩ := exactFunctorAdditivity W V i p hs
  let a' : C(T, compactKSpace W) :=
    ⟨fun t => a t, continuous_intoKification (TopCat.of (KSpace W)) a⟩
  let H' := (fromKification (TopCat.of (KSpace V))).comp
    (H.comp ((ContinuousMap.id I).prodMap a'))
  refine ⟨⟨⟨H', fun t => h₀ (a' t), fun t => h₁ (a' t)⟩, ?_⟩⟩
  intro θ t ht
  have ht' : t = t₀ := Set.mem_singleton_iff.mp ht
  subst t
  change H (θ, a t₀) = (KMap W V F₂.val F₂.property).map (a t₀)
  rw [ha]
  exact (hfix θ).trans (KMap W V F₂.val F₂.property).point.symm

end FunctorAdditivity

end KTheoryFoundations.Waldhausen

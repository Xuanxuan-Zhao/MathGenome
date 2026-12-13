import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SheafKInjective
import Mathlib.Algebra.Homology.Double
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ClosedDerivedPullback
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.ScalarExtensionTransport

/-!
# Derived pullback on unbounded complexes of module sheaves

We use a functorial resolution whose stalks are K-projective. The generator
is the sheafification of the coproduct of the free Yoneda presheaves. Each
stalk of this generator is projective since skyscraper sheaves carry
surjections to sectionwise surjections.

Factor the map from zero to a complex using disks on the generator and
the inclusions of their boundaries. Lifting against these maps gives
an epimorphism with acyclic kernel. For each stalk, adjunction transfers
the complementary lifting property to a lift through the contractible
mapping cocone of the identity of any acyclic target.

A quasi-isomorphism between resolutions is therefore a homotopy equivalence
on stalks. Extension of scalars preserves these equivalences. The resolution
thus computes an absolute left derived functor, giving the adjunction by
Mathlib's derived adjunction theorem. See also Stacks Project, Tag 06YI.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
universe u
noncomputable section
set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 800000
namespace GeoVolumeTwo.ClosedDerivedPullback
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

section
variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W]
  {R : C ⥤ C} (ε : R ⟶ 𝟭 C) (hε : ∀ X, W (ε.app X))
  {F : C ⥤ H} {P : D ⥤ H} (α : L ⋙ P ⟶ F)
  (hα : ∀ X, IsIso (α.app (R.obj X)))

include hε hα in
theorem derivedOfResolution : P.IsLeftDerivedFunctor α W := by
  rw [isLeftDerivedFunctor_iff_isRightKanExtension, isRightKanExtension_iff]
  have hi (G : D ⥤ H) (X : C) : IsIso ((L ⋙ G).map (ε.app X)) :=
    by have := Localization.inverts L W _ (hε X); exact G.map_isIso _
  let T := (whiskeringLeft C D H).obj L
  have : T.Full := Localization.full_whiskeringLeft L W H
  have aux (G : D ⥤ H) (β : L ⋙ G ⟶ F) :
      ∃! f : G ⟶ P, whiskerLeft L f ≫ α = β := by
    have ha : IsIso (whiskerLeft R α) := (NatTrans.isIso_iff_isIso_app _).2 (fun X => hα X)
    let e : R ⋙ L ⋙ G ⟶ L ⋙ G := whiskerRight ε (L ⋙ G)
    have he : IsIso e := (NatTrans.isIso_iff_isIso_app _).2 (fun X => hi G X)
    let δ : L ⋙ G ⟶ L ⋙ P := inv e ≫ whiskerLeft R β ≫ inv (whiskerLeft R α) ≫
      whiskerRight ε (L ⋙ P)
    have eq : whiskerLeft L (T.preimage δ) = δ := T.map_preimage δ
    have hd : whiskerLeft L (T.preimage δ) ≫ α = β := by
      have comm : whiskerRight ε (L ⋙ P) ≫ α =
          whiskerLeft R α ≫ whiskerRight ε F := by
        ext X
        exact α.naturality _
      rw [eq]
      unfold δ
      simp only [Category.assoc, comm, IsIso.inv_hom_id_assoc]
      rw [IsIso.inv_comp_eq]
      ext X
      exact (β.naturality _).symm
    refine ⟨T.preimage δ, hd, ?_⟩
    intro f hf
    apply Localization.natTrans_ext L W
    intro X
    have hm : IsIso (G.map (L.map (ε.app X))) := hi G X
    have hh : f.app (L.obj (R.obj X)) = (T.preimage δ).app (L.obj (R.obj X)) := by
      rw [← cancel_mono (α.app (R.obj X))]
      exact congr_app (Eq.trans hf hd.symm) _
    rw [← cancel_epi (G.map (L.map (ε.app X)))]
    exact (f.naturality _).trans ((congrArg (· ≫ P.map (L.map (ε.app X))) hh).trans
      ((T.preimage δ).naturality _).symm)
  refine ⟨IsTerminal.ofUniqueHom (fun s => CostructuredArrow.homMk
    (aux s.left s.hom).exists.choose (aux s.left s.hom).exists.choose_spec) ?_⟩
  intro s m
  apply CostructuredArrow.hom_ext
  exact (aux s.left s.hom).unique m.w (aux s.left s.hom).exists.choose_spec
end

section
variable {C D B E : Type*} [Category* C] [Category* D] [Category* B] [Category* E]
  {L : C ⥤ D} {M : B ⥤ E} (W : MorphismProperty C) (V : MorphismProperty B)
  [L.IsLocalization W] [M.IsLocalization V]
  {G : C ⥤ B} {F : B ⥤ C} (a : G ⊣ F)
  {F' : E ⥤ D} (b : M ⋙ F' ≅ F ⋙ L)
  {R : C ⥤ C} (ε : R ⟶ 𝟭 C) (hε : ∀ X, W (ε.app X))

include V a b hε in
theorem adjointOfResolution (hR : W.IsInvertedBy (R ⋙ G ⋙ M))
    (hr : ∀ X, IsIso ((G ⋙ M).map (ε.app (R.obj X)))) :
    ∃ P : D ⥤ E, Nonempty (P ⊣ F') ∧ Nonempty (L ⋙ P ≅ R ⋙ G ⋙ M) := by
  let P := Localization.lift _ hR L
  let e : L ⋙ P ≅ R ⋙ G ⋙ M := Localization.fac _ hR L
  let α : L ⋙ P ⟶ G ⋙ M := e.hom ≫ whiskerRight ε (G ⋙ M)
  have ha (X : C) : IsIso (α.app (R.obj X)) := by
    change IsIso (e.hom.app _ ≫ (G ⋙ M).map (ε.app (R.obj X)))
    have := hr X
    infer_instance
  have := derivedOfResolution W ε hε α ha
  have := derivedOfResolution W ε hε
    ((associator L P F').inv ≫ whiskerRight α F') (fun X => by
      have := ha X
      simp only [NatTrans.comp_app, whiskerRight_app]
      infer_instance)
  have := isRightDerivedFunctor_of_inverts V F' b
  have : (F' ⋙ P).IsRightDerivedFunctor (whiskerRight b.inv P ≫ (associator M F' P).hom) V :=
    isRightDerivedFunctor_of_inverts V (F' ⋙ P)
      ((associator M F' P).symm ≪≫ isoWhiskerRight b P)
  exact ⟨P, ⟨a.derived W V α b.inv⟩, ⟨e⟩⟩
end

open HomologicalComplex DerivedCategory
variable {Z X : Scheme.{u}} (i : Z ⟶ X)

abbrev pullComplex :=
  (Scheme.Modules.pullback i).mapHomologicalComplex (.up ℤ)

theorem pullbackOfResolution [PreservesFiniteColimits (Scheme.Modules.pushforward i)]
    (R : CochainComplex X.Modules ℤ ⥤ CochainComplex X.Modules ℤ)
    (ε : R ⟶ 𝟭 _) (hε : ∀ K, QuasiIso (ε.app K))
    (hr : ∀ {K J} (f : R.obj K ⟶ R.obj J), QuasiIso f → QuasiIso ((pullComplex i).map f)) :
    ∃ P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules,
      Nonempty (P ⊣ (Scheme.Modules.pushforward i).mapDerivedCategory) ∧
      Nonempty (Q ⋙ P ≅ R ⋙ pullComplex i ⋙ Q) := by
  let a := Specs.DerivedFormalization.ScalarExtensionTransport.cochainAdjunction
    (Scheme.Modules.pullbackPushforwardAdjunction i)
  apply adjointOfResolution (quasiIso X.Modules (.up ℤ)) (quasiIso Z.Modules (.up ℤ))
    a (Scheme.Modules.pushforward i).mapDerivedCategoryFactors ε hε
  · intro K J f hf
    apply (isIso_Q_map_iff_quasiIso Z.Modules _).mpr
    apply hr
    have := hε J
    have := hε K
    have : QuasiIso f := hf
    rw [← quasiIso_iff_comp_right (R.map f) (ε.app J), ε.naturality]
    exact inferInstanceAs (QuasiIso (ε.app K ≫ f))
  · intro K
    exact (isIso_Q_map_iff_quasiIso Z.Modules _).mpr (hr _ (hε _))

section Cells
open MorphismProperty ZeroObject
variable {C : Type (u+1)} [Category.{u} C] [Abelian C]
abbrev Ch (C : Type (u+1)) [Category.{u} C] [Abelian C] := CochainComplex C ℤ
variable (G : C) (n : ℤ)

abbrev disk : Ch C :=
  double (𝟙 G) (show (ComplexShape.up ℤ).Rel n (n+1) from rfl)

abbrev sphere : Ch C := (single C (.up ℤ) (n+1)).obj G

def boundary : sphere G n ⟶ disk G n :=
  mkHomFromSingle (K := disk G n)
    (doubleXIso₁ (𝟙 G) (show (ComplexShape.up ℤ).Rel n (n+1) from rfl) (by omega)).inv
    (fun k _ => by rw [double_d_eq_zero₀ _ _ _ _ (by omega), comp_zero])

def cells : MorphismProperty (Ch C) :=
  ofHoms (fun j : ℤ => boundary G j) ⊔
  ofHoms (fun j : ℤ => (0 : (0 : Ch C) ⟶ disk G j))

variable {G} {A B : Ch C} (hG : IsSeparator G) {p : A ⟶ B} (hp : (cells G).rlp p)
include hp hG

lemma epi_of_cells : Epi p := by
  apply epi_of_epi_f
  intro j
  constructor
  intro Y f g h
  apply hG.def
  intro t
  let b : disk G j ⟶ B := mkHomFromDouble _ (by omega) t (t ≫ B.d j (j+1))
    (by simp) (fun _ _ => by simp)
  have := hp (0 : (0 : Ch C) ⟶ disk G j) (Or.inr (ofHoms.mk j))
  let s : CommSq 0 (0 : (0 : Ch C) ⟶ disk G j) p b := ⟨by simp⟩
  rw [← cancel_epi (doubleXIso₀ (𝟙 G) (show (ComplexShape.up ℤ).Rel j (j+1) from rfl)).hom,
    ← Category.assoc, ← Category.assoc _ t g]
  have eq : (doubleXIso₀ (𝟙 G) (show (ComplexShape.up ℤ).Rel j (j+1) from rfl)).hom ≫ t =
      b.f j := (mkHomFromDouble_f₀ ..).symm
  rw [eq, ← s.fac_right, comp_f, Category.assoc, h, Category.assoc]

lemma kernel_acyclic_of_cells : (kernel p).Acyclic := by
  intro j
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, j = m+1 := ⟨j-1, by omega⟩
  let K := kernel p
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← cancel_epi (K.homologyπ (m+1)), Category.comp_id, comp_zero]
  apply hG.def
  intro t
  let a : sphere G m ⟶ K := mkHomFromSingle (t ≫ K.iCycles (m+1))
    (fun _ _ => by simp)
  have := hp (boundary G m) (Or.inl (ofHoms.mk m))
  let s : CommSq (a ≫ kernel.ι p) (boundary G m) p 0 := ⟨by simp⟩
  let l : disk G m ⟶ K := kernel.lift p s.lift s.fac_right
  have hl : boundary G m ≫ l = a := by
    rw [← cancel_mono (kernel.ι p), Category.assoc, show l ≫ kernel.ι p = s.lift from
      kernel.lift_ι _ _ _, s.fac_left]
  have eq := congrArg (fun f : sphere G m ⟶ K => f.f (m+1)) hl
  simp only [comp_f, boundary, a, mkHomFromSingle_f, Category.assoc,
    cancel_epi] at eq
  let u := (doubleXIso₀ (𝟙 G) (show (ComplexShape.up ℤ).Rel m (m+1) from rfl)).inv ≫ l.f m
  have ht : u ≫ K.toCycles m (m+1) = t := by
    rw [← cancel_mono (K.iCycles (m+1)), Category.assoc, toCycles_i]
    unfold u
    rw [Category.assoc, l.comm, double_d _ _ (by omega)]
    simp [eq]
  rw [← ht, Category.assoc, toCycles_comp_homologyπ, comp_zero, comp_zero]

lemma quasiIso_of_cells : QuasiIso p := by
  have := epi_of_cells hG hp
  have hs : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
  have hz (j : ℤ) := (exactAt_iff_isZero_homology _ _).mp (kernel_acyclic_of_cells hG hp j)
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (homologyMap p j) := (hs.homology_exact₂ j).mono_g ((hz _).eq_of_src _ _)
  have : Epi (homologyMap p j) :=
    (hs.homology_exact₃ j (j+1) (by simp)).epi_f ((hz _).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _
end Cells

section Resolution
open MorphismProperty ZeroObject IsGrothendieckAbelian
variable {C : Type (u+1)} [Category.{u} C] [Abelian C]

lemma cells_mono (G : C) : cells G ≤ monomorphisms _ := by
  apply sup_le <;> rintro _ _ _ ⟨n⟩
  · apply mono_of_mono_f
    intro j
    by_cases hj : j = n + 1
    · subst j
      rw [boundary, mkHomFromSingle_f]
      infer_instance
    · exact (isZero_single_obj_X _ _ _ _ hj).mono _
  · exact (isZero_zero _).mono _

instance (G : C) : IsSmall.{u} (cells G) := by
  unfold cells
  rw [sup_eq_iSup]
  refine @isSmall_iSup _ _ _ _ _ ?_
  intro b
  cases b
  · exact isSmall_ofHoms.{u} (fun j : ℤ => (0 : (0 : Ch C) ⟶ disk G j))
  · exact isSmall_ofHoms.{u} (fun j : ℤ => boundary G j)

variable [IsGrothendieckAbelian.{u} C]

/-- A uniform smallness bound for all the domains of a small family of monos. -/
lemma smallObjectOfMonos (S : MorphismProperty C) [IsSmall.{u} S]
    (hS : S ≤ monomorphisms _) : HasSmallObjectArgument.{u} S := by
  have : LocallySmall.{u} C := locallySmall_self C
  have : Small.{u} (Σ f : S.toSet, Subobject f.val.left) := by
    refine @small_sigma _ _ (IsSmall.small_toSet (W := S)) ?_
    intro f
    exact small_subobject C f.val.left
  obtain ⟨κ, hκ', hκ⟩ := HasCardinalLT.exists_regular_cardinal.{u}
    (Σ f : S.toSet, Subobject f.val.left)
  have : Fact κ.IsRegular := ⟨hκ'⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ'.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  refine ⟨κ, inferInstance, inferInstance, { preservesColimit := ?_ }⟩
  intro A B X Y i hi f hf
  let chain : (monomorphisms C).TransfiniteCompositionOfShape κ.ord.ToType f :=
    { toTransfiniteCompositionOfShape := hf.toTransfiniteCompositionOfShape
      map_mem j hj := by
        have ht := (hf.attachCells j hj).pushouts_coproducts
        simp only [ofHoms_homFamily] at ht
        refine (?_ : _ ≤ monomorphisms _) _ ht
        rw [pushouts_le_iff, coproducts_le_iff]
        exact hS }
  have (j j' : κ.ord.ToType) (φ : j ⟶ j') : Mono (chain.F.map φ) := chain.mem_map φ
  apply preservesColimit_coyoneda_obj_of_mono (Y := chain.F) (κ := κ)
  exact hκ.of_injective (Sigma.mk (β := fun f : S.toSet => Subobject f.val.left)
    ⟨Arrow.mk i, hi⟩) (by intro x y e; simpa using e)

instance (G : C) : HasSmallObjectArgument.{u} (cells G) :=
  smallObjectOfMonos _ (cells_mono G)

def zeroArrow : Ch C ⥤ Arrow (Ch C) where
  obj K := Arrow.mk (0 : 0 ⟶ K)
  map f := Arrow.homMk (𝟙 _) f (by simp)

def resolution (G : C) : Ch C ⥤ Ch C :=
  zeroArrow ⋙ (functorialFactorizationData (cells G).rlp.llp (cells G).rlp).Z

def augmentation (G : C) : resolution G ⟶ 𝟭 _ :=
  whiskerLeft zeroArrow (functorialFactorizationData (cells G).rlp.llp (cells G).rlp).p

lemma augmentation_quasiIso {G : C} (hG : IsSeparator G) (K : Ch C) :
    QuasiIso ((augmentation G).app K) :=
  quasiIso_of_cells hG
    ((functorialFactorizationData (cells G).rlp.llp (cells G).rlp).hp (zeroArrow.obj K))

lemma resolution_llp (G : C) (K : Ch C) :
    (cells G).rlp.llp (0 : 0 ⟶ (resolution G).obj K) := by
  let d := functorialFactorizationData (cells G).rlp.llp (cells G).rlp
  have h : d.i.app (zeroArrow.obj K) = (0 : 0 ⟶ (resolution G).obj K) :=
    (isZero_zero _).eq_of_src _ _
  rw [← h]
  exact d.hi _
end Resolution

open LinearAlgebraicGroups.FlatCohomology
open private moduleStalk skyscraperModuleFunctor moduleStalkAdjunction pullbackStalk moduleStalk_map_forget skyIso skySubsingleton from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback

section Lift
open MorphismProperty CochainComplex ZeroObject
variable {C : Type (u+1)} [Category.{u} C] [Abelian C]
  {G : C} {A B : Ch C} (p : A ⟶ B)

def fillDisk (n : ℤ) (t : G ⟶ A.X n) : disk G n ⟶ A :=
  mkHomFromDouble _ (by omega) t (t ≫ A.d n (n+1)) (by simp) (fun _ _ => by simp)

lemma disk_ext (n : ℤ) {f g : disk G n ⟶ A} (h : f.f n = g.f n) : f = g := by
  apply from_double_hom_ext h
  have : IsIso ((disk G n).d n (n+1)) := by
    rw [double_d _ _ (by omega)]
    infer_instance
  rw [← cancel_epi ((disk G n).d n (n+1)), ← f.comm, ← g.comm, h]

theorem cells_rlp
    (surj : ∀ n (b : G ⟶ B.X n), ∃ t, t ≫ p.f n = b)
    (solve : ∀ n (a : G ⟶ A.X (n+1)) (b : G ⟶ B.X n),
      a ≫ A.d (n+1) (n+1+1) = 0 → a ≫ p.f (n+1) = b ≫ B.d n (n+1) →
      ∃ t, t ≫ A.d n (n+1) = a ∧ t ≫ p.f n = b) : (cells G).rlp p := by
  intro U V j hj
  change ofHoms (fun n : ℤ => boundary G n) j ∨
    ofHoms (fun n : ℤ => (0 : (0 : Ch C) ⟶ disk G n)) j at hj
  rcases hj with h | h <;> obtain ⟨n⟩ := h
  · constructor
    intro f g sq
    let e := singleObjXSelf (.up ℤ) (n+1) G
    let d := doubleXIso₀ (𝟙 G) (show (ComplexShape.up ℤ).Rel n (n+1) from rfl)
    obtain ⟨t, ht, ht'⟩ := solve n (e.inv ≫ f.f _) (d.inv ≫ g.f _) (by
      rw [Category.assoc, f.comm, single_obj_d, zero_comp, comp_zero]) (by
      have eq := congrArg (fun k : sphere G n ⟶ B => k.f (n+1)) sq.w
      change f.f _ ≫ p.f _ = (boundary G n).f _ ≫ g.f _ at eq
      rw [Category.assoc, eq, Category.assoc, g.comm, double_d _ _ (by omega)]
      simp [e, d, boundary])
    refine ⟨⟨{ l := fillDisk n t, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply from_single_hom_ext
      simp [boundary, fillDisk, ht, e]
    · apply disk_ext
      simp [fillDisk, ht', d]
  · constructor
    intro f g sq
    let d := doubleXIso₀ (𝟙 G) (show (ComplexShape.up ℤ).Rel n (n+1) from rfl)
    obtain ⟨t, ht⟩ := surj n (d.inv ≫ g.f n)
    refine ⟨⟨{ l := fillDisk n t, fac_left := (isZero_zero _).eq_of_src _ _, fac_right := ?_ }⟩⟩
    apply disk_ext
    simp [fillDisk, ht, d]
end Lift

section
open CochainComplex ZeroObject
variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [Abelian C] [Abelian D]
    {L : C ⥤ D} {H : D ⥤ C} [L.Additive] [H.Additive] (a : L ⊣ H)
    (G : C) [Projective (L.obj G)]
include a

omit [H.Additive] in
lemma solveRight {K : Ch D} (hK : K.Acyclic) (n : ℤ) (b : G ⟶ H.obj (K.X (n+1)))
    (hb : b ≫ H.map (K.d (n+1) (n+1+1)) = 0) :
    ∃ t, t ≫ H.map (K.d n (n+1)) = b := by
  have he := (exactAt_iff' K n (n+1) (n+1+1) (by simp) (by simp)).mp (hK _)
  have hz : (a.homEquiv _ _).symm b ≫ K.d (n+1) (n+1+1) = 0 := by
    rw [← a.homEquiv_naturality_right_symm, hb, Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
  refine ⟨a.homEquiv _ _ (he.liftFromProjective _ hz), ?_⟩
  rw [← a.homEquiv_naturality_right, ← Equiv.eq_symm_apply]
  exact he.liftFromProjective_comp _ hz

lemma cells_rlp_right {A B : Ch D} (p : A ⟶ B) (hA : A.Acyclic) (hB : B.Acyclic)
    (hp : ∀ n, Epi (p.f n)) :
    (cells G).rlp ((H.mapHomologicalComplex (.up ℤ)).map p) := by
  have surj (n : ℤ) (b : G ⟶ H.obj (B.X n)) : ∃ t, t ≫ H.map (p.f n) = b := by
    refine ⟨a.homEquiv _ _ (Projective.factorThru ((a.homEquiv _ _).symm b) (p.f n)), ?_⟩
    rw [← a.homEquiv_naturality_right, Projective.factorThru_comp, Equiv.apply_symm_apply]
  apply cells_rlp _ surj
  intro n x y hx he
  change G ⟶ H.obj (B.X n) at y
  change G ⟶ H.obj (A.X (n+1)) at x
  obtain ⟨t, ht⟩ := solveRight a G hA n x hx
  have hy : (y - t ≫ H.map (p.f n)) ≫ H.map (B.d n (n+1)) = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, ← H.map_comp, p.comm, H.map_comp,
      ← Category.assoc, ht, sub_eq_zero]
    exact he.symm
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1, by omega⟩
  obtain ⟨s, hs⟩ := solveRight a G hB m _ hy
  obtain ⟨u, hu⟩ := surj m s
  refine ⟨t + u ≫ H.map (A.d m (m+1)), ?_, ?_⟩
  · change _ ≫ H.map (A.d _ _) = _
    rw [Preadditive.add_comp, ht, Category.assoc, ← H.map_comp, d_comp_d, Functor.map_zero, comp_zero, add_zero]
  · change _ ≫ H.map (p.f _) = _
    rw [Preadditive.add_comp, Category.assoc, ← H.map_comp, ← p.comm, H.map_comp,
      ← Category.assoc u, hu, hs, add_sub_cancel]

theorem resolution_projective [IsGrothendieckAbelian.{u} C] (K : Ch C) :
    CochainComplex.IsKProjective ((L.mapHomologicalComplex (.up ℤ)).obj ((resolution G).obj K)) where
  nonempty_homotopy_zero {B} f hB := by
    let p := mappingCocone.fst (𝟙 B)
    have hc : Homotopy (𝟙 (mappingCocone (𝟙 B))) 0 := by
      simpa [mappingCocone] using (mappingCone.homotopyToZeroOfId B).shift (-1)
    have ha : (mappingCocone (𝟙 B)).Acyclic := by
      intro n
      rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
      simpa using hc.homologyMap_eq n
    have hp (n : ℤ) : Epi (p.f n) :=
      epi_of_epi_fac (mappingCocone.inl_v_fst_f (𝟙 B) n)
    let e := Specs.DerivedFormalization.ScalarExtensionTransport.cochainAdjunction a
    have := resolution_llp G K _ (cells_rlp_right a G p ha hB hp)
    let sq : CommSq 0 (0 : 0 ⟶ (resolution G).obj K)
        ((H.mapHomologicalComplex (.up ℤ)).map p) (e.homEquiv _ _ f) := ⟨by simp⟩
    let g := (e.homEquiv _ _).symm sq.lift
    have eq : g ≫ p = f := by
      apply (e.homEquiv _ _).injective
      rw [e.homEquiv_naturality_right, show e.homEquiv _ _ g = sq.lift from
        Equiv.apply_symm_apply _ _]
      exact sq.fac_right
    refine ⟨(Homotopy.ofEq eq.symm).trans ?_⟩
    simpa using ((hc.compLeft g).compRight p)
end

open Opposite PresheafOfModules
open scoped AlgebraicGeometry
set_option backward.defeqAttrib.useBackward true

def freeGenerator (X : Scheme.{u}) : PresheafOfModules.{u} X.ringCatSheaf.obj :=
  ∐ (yoneda ⋙ free X.ringCatSheaf.obj).obj

lemma freeGenerator_projective (X : Scheme.{u}) : Projective (freeGenerator X) where
  factors {A B} f p hp := by
    let F := (yoneda ⋙ free X.ringCatSheaf.obj).obj
    have h (U : X.Opens) : ∃ t : F U ⟶ A, t ≫ p = Sigma.ι F U ≫ f := by
      obtain ⟨s, hs⟩ := PresheafOfModules.surjective_of_epi p (op U)
        (freeYonedaEquiv (Sigma.ι F U ≫ f))
      refine ⟨freeYonedaEquiv.symm s, freeYonedaEquiv.injective ?_⟩
      rw [freeYonedaEquiv_comp, Equiv.apply_symm_apply, hs]
    choose t ht using h
    refine ⟨Sigma.desc t, ?_⟩
    apply Sigma.hom_ext
    intro U
    rw [Sigma.ι_comp_desc_assoc, ht]

abbrev sheafify (X : Scheme.{u}) : PresheafOfModules.{u} X.ringCatSheaf.obj ⥤ X.Modules :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

def generator (X : Scheme.{u}) := (sheafify X).obj (freeGenerator X)

lemma generator_separates (X : Scheme.{u}) : IsSeparator (generator X) := by
  have : (SheafOfModules.forget.{u} X.ringCatSheaf ⋙ PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).Faithful :=
    (sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)).fullyFaithfulROfIsIsoCounit.faithful
  exact (freeYoneda.isSeparating X.ringCatSheaf.obj).isSeparator_coproduct.leftAdjoint_obj
    (sheafificationAdjunction (𝟙 X.ringCatSheaf.obj))

local instance (x : X) (U : X.Opens) : Decidable (x ∈ U) := Classical.propDecidable _

lemma sky_surjective (x : X) {M N : ModuleCat.{u} (X.presheaf.stalk x)}
    (p : M ⟶ N) [Epi p] (U : X.Opens) :
    Function.Surjective (((skyscraperPresheafFunctor x).map ((forget₂ _ Ab).map p)).app
      (op U)) := by
  intro t
  by_cases hx : x ∈ U
  · have eq : ((skyscraperPresheafFunctor x).map ((forget₂ _ Ab).map p)).app (op U) ≫
          (skyIso x N U hx).hom =
          (skyIso x M U hx).hom ≫ (forget₂ _ Ab).map p := by
      change (SkyscraperPresheafFunctor.map' x ((forget₂ _ Ab).map p)).app (op U) ≫ _ = _
      simp only [SkyscraperPresheafFunctor.map'_app, dite_eq_left hx, skyIso,
        eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    obtain ⟨s, hs⟩ := (ModuleCat.epi_iff_surjective p).mp inferInstance
      ((skyIso x N U hx).hom t)
    refine ⟨(skyIso x M U hx).inv s, ?_⟩
    apply (skyIso x N U hx).addCommGroupIsoToAddEquiv.injective
    have e := congrArg (fun f => (f : _ ⟶ AddCommGrpCat.of N) ((skyIso x M U hx).inv s)) eq
    refine e.trans ?_
    change p ((skyIso x M U hx).hom ((skyIso x M U hx).inv s)) = _
    rw [show (skyIso x M U hx).hom ((skyIso x M U hx).inv s) = s from
      (skyIso x M U hx).addCommGroupIsoToAddEquiv.apply_symm_apply s]
    exact hs
  · exact ⟨0, (skySubsingleton x N U hx).elim _ _⟩

lemma generator_projective (x : X) : Projective ((moduleStalk x).obj (generator X)) := by
  let a := sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
  have : (skyscraperModuleFunctor x ⋙ SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).PreservesEpimorphisms := by
    constructor
    intro M N p hp
    apply PresheafOfModules.epi_of_surjective
    intro U
    exact sky_surjective x p U.unop
  exact (a.comp (moduleStalkAdjunction x)).map_projective _ (freeGenerator_projective X)

abbrev stalk (x : X) := moduleStalk x

local instance (x : X) : (stalk x).IsLeftAdjoint := (moduleStalkAdjunction x).isLeftAdjoint
local instance (x : X) : (skyscraperModuleFunctor x).IsRightAdjoint :=
  (moduleStalkAdjunction x).isRightAdjoint

local instance (x : X) : (stalk x).Additive := by
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts (stalk x)
  exact Functor.additive_of_preservesBinaryBiproducts _
local instance (x : X) : (skyscraperModuleFunctor x).Additive := by
  let := preservesBinaryBiproducts_of_preservesBinaryProducts (skyscraperModuleFunctor x)
  exact Functor.additive_of_preservesBinaryBiproducts _

local instance (x : X) : (stalk x).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

abbrev stalkComplex (x : X) := (stalk x).mapHomologicalComplex (.up ℤ)

theorem stalk_projective (x : X) (K : Ch X.Modules) :
    CochainComplex.IsKProjective ((stalkComplex x).obj ((resolution (generator X)).obj K)) := by
  have := generator_projective x
  exact resolution_projective (moduleStalkAdjunction x) (generator X) K

lemma quasiIso_of_stalk {A B : Ch X.Modules} (f : A ⟶ B)
    (h : ∀ x : X, QuasiIso ((stalkComplex x).map f)) : QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf X.ringCatSheaf)).mp
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro x
  change IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map (homologyMap f n).mapPresheaf)
  rw [← moduleStalk_map_forget]
  refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
  have hm := (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (h x) n)
  let e := (A.sc n).mapHomologyIso (stalk x)
  let d := (B.sc n).mapHomologyIso (stalk x)
  have eq : homologyMap ((stalkComplex x).map f) n ≫ d.hom =
      e.hom ≫ (stalk x).map (homologyMap f n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map f) (stalk x)
  rw [← isIso_comp_left_iff e.hom, ← eq]
  infer_instance

/-- The ordinary pullback of a resolution computes base change at each stalk. -/
def pullStalkIso (z : Z) :
    pullComplex i ⋙ stalkComplex z ≅
      stalkComplex (i z) ⋙ (ModuleCat.extendScalars.{u,u,u}
        (i.stalkMap z).hom).mapHomologicalComplex (.up ℤ) :=
  Functor.mapHomologicalComplexCompIso (pullbackStalk i z) (.up ℤ) ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl
      (moduleStalk (i z) ⋙ ModuleCat.extendScalars.{u,u,u} (i.stalkMap z).hom)) (.up ℤ)).symm

lemma pull_quasiIso {K J : Ch X.Modules}
    (f : (resolution (generator X)).obj K ⟶ (resolution (generator X)).obj J)
    (hf : QuasiIso f) : QuasiIso ((pullComplex i).map f) := by
  apply quasiIso_of_stalk
  intro z
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso (pullStalkIso i z)
    (Arrow.mk f))).mpr
  have := stalk_projective (i z) K
  have := stalk_projective (i z) J
  have h := (CochainComplex.IsKProjective.quasiIso_iff ((stalkComplex (i z)).map f)).mp
    (quasiIso_map_of_preservesHomology f (stalk (i z)))
  let E := ModuleCat.extendScalars.{u,u,u} (i.stalkMap z).hom
  have : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (i.stalkMap z).hom).isLeftAdjoint
  have : E.Additive := by
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
    exact Functor.additive_of_preservesBinaryBiproducts E
  exact homotopyEquivalences_le_quasiIso _ _ _
    (E.homotopyEquivalences_mapHomologicalComplex_map _ h)

theorem resolvedPullback [PreservesFiniteColimits (Scheme.Modules.pushforward i)] :
    ∃ P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules,
      Nonempty (P ⊣ (Scheme.Modules.pushforward i).mapDerivedCategory) ∧
      Nonempty (Q ⋙ P ≅ resolution (generator X) ⋙ pullComplex i ⋙ Q) :=
  pullbackOfResolution i _ (augmentation _) (augmentation_quasiIso (generator_separates X))
    (pull_quasiIso i)

/-- Compute any chosen left adjoint of derived pushforward on complexes. -/
def resolutionComparison [PreservesFiniteColimits (Scheme.Modules.pushforward i)]
    {P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
    (a : P ⊣ (Scheme.Modules.pushforward i).mapDerivedCategory) :
    Q ⋙ P ≅ resolution (generator X) ⋙ pullComplex i ⋙ Q :=
  let h := (resolvedPullback i).choose_spec
  isoWhiskerLeft Q (a.leftAdjointUniq h.1.some) ≪≫ h.2.some

open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf (RegularChart)

theorem existsPullback [IsClosedImmersion i] (c : ℕ)
    (_h : ∀ z : Z, ∃ B : RegularChart i c, i z ∈ B.U.1)
    [PreservesFiniteColimits (Scheme.Modules.pushforward i)] :
    ∃ P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules,
      Nonempty (P ⊣ (Scheme.Modules.pushforward i).mapDerivedCategory) ∧
      ∃ (R : CochainComplex X.Modules ℤ ⥤ CochainComplex X.Modules ℤ)
        (ε : R ⟶ 𝟭 _), (∀ K, QuasiIso (ε.app K)) ∧
        Nonempty (DerivedCategory.Q ⋙ P ≅
          R ⋙ (Scheme.Modules.pullback i).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) := by
  obtain ⟨P, a, e⟩ := resolvedPullback i
  exact ⟨P, a, resolution (generator X), augmentation _,
    augmentation_quasiIso (generator_separates X), e⟩

end GeoVolumeTwo.ClosedDerivedPullback

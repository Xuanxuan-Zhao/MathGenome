import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ModuleStability
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredInversion
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MonObj
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.StructuredInversion
open TelescopeSpec TriangleSpec ConvolutionSpec OrthogonalComparison LevelSpec ModuleStabilitySpec
open StructuredInversionSpec BraidedCategory
universe u v w
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]
  {D B : C} (x : D ⟶ 𝟙_ C) (i : 𝟙_ C ⟶ B)

def act : tensorLeft D ⟶ 𝟭 C := (tensoringLeft C).map x ≫
  (NatIso.ofComponents (fun M => λ_ M) (fun f => leftUnitor_naturality f) :
    tensorLeft (𝟙_ C) ≅ 𝟭 C).hom

def addUnit : 𝟭 C ⟶ tensorLeft B :=
  (NatIso.ofComponents (fun M => λ_ M) (fun f => leftUnitor_naturality f) :
    tensorLeft (𝟙_ C) ≅ 𝟭 C).inv ≫ (tensoringLeft C).map i

lemma transport {M N : C} (e : M ≅ N) (h : Local x M) : Local x N := by
  have : IsIso ((act x).app M) := h
  change IsIso ((act x).app N)
  have h₁ : (act x).app N = (tensorLeft D).map e.inv ≫ (act x).app M ≫ e.hom := by
    rw [← Category.assoc,(act x).naturality]; simp
  rw [h₁]; infer_instance

lemma assocAct (M N : C) : scalar x M ▷ N = (α_ D M N).hom ≫ scalar x (M ⊗ N) := by
  unfold scalar; rw [comp_whiskerRight,leftUnitor_whiskerRight,associator_naturality_left_assoc]

lemma tensorLocal (M N : C) (h : Local x M) : Local x (M ⊗ N) := by
  have : IsIso (scalar x M) := h
  unfold Local
  have : IsIso ((α_ D M N).hom ≫ scalar x (M ⊗ N)) := by rw [← assocAct]; infer_instance
  exact IsIso.of_isIso_comp_left (α_ D M N).hom _

lemma flip (M : C) : StructuredInversionSpec.insert i M ≫ (β_ B M).hom =
    (ρ_ M).inv ≫ M ◁ i := by
  simp [StructuredInversionSpec.insert,braiding_naturality_left]

lemma insTensor (M N : C) :
    StructuredInversionSpec.insert i M ▷ N ≫ (α_ B M N).hom =
      StructuredInversionSpec.insert i (M ⊗ N) := by
  unfold StructuredInversionSpec.insert; rw [comp_whiskerRight,Category.assoc,associator_naturality_left,leftUnitor_inv_whiskerRight]; simp

lemma adjBij {F G : C ⥤ C} (a : F ⊣ G) {X Y : C} (f : X ⟶ Y) (Z : C) :
    Function.Bijective (fun g : F.obj Y ⟶ Z => F.map f ≫ g) ↔
    Function.Bijective (fun g : Y ⟶ G.obj Z => f ≫ g) := by
  rw [← Function.Bijective.of_comp_iff' (a.homEquiv X Z).bijective (fun g : F.obj Y ⟶ Z => F.map f ≫ g)]
  simp only [Function.comp_def,a.homEquiv_naturality_left]
  exact Function.Bijective.of_comp_iff (fun g : Y ⟶ G.obj Z => f ≫ g) (a.homEquiv Y Z).bijective

lemma preIso {X Y : C} (f : X ⟶ Y) [IsIso f] (Z : C) :
    Function.Bijective (fun g : Y ⟶ Z => f ≫ g) :=
  (isIso_iff_coyoneda_map_bijective f).mp inferInstance Z

variable [(tensorLeft D).IsEquivalence]
lemma byTests {Y : C} (h : ∀ M, Function.Bijective (fun g : M ⟶ Y => scalar x M ≫ g)) : Local x Y := by
  let F := tensorLeft D
  apply isIso_of_yoneda_map_bijective
  intro Z
  let M := F.objPreimage Z
  let e : F.obj M ≅ Z := F.objObjPreimageIso Z
  have k : Function.Bijective (fun g : F.obj M ⟶ F.obj Y => g ≫ scalar x Y) := by
    apply (Function.Bijective.of_comp_iff _ ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective M Y)).mp
    have eq : (fun g : M ⟶ Y => F.map g ≫ scalar x Y) = (fun g => scalar x M ≫ g) :=
      funext fun g => (act x).naturality g
    rw [Function.comp_def,eq]; exact h M
  apply (Function.Bijective.of_comp_iff' (preIso e.hom Y) _).mp
  have w := k.comp (preIso e.hom (F.obj Y))
  simp only [Function.comp_def,Category.assoc] at w ⊢
  exact w

lemma tests (Y : C) (hy : Local x Y) (M : C) :
    Function.Bijective (fun f : M ⟶ Y => scalar x M ≫ f) := by
  have : IsIso (scalar x Y) := hy
  have eq : (fun g : M ⟶ Y => (tensorLeft D).map g ≫ scalar x Y) = (fun g => scalar x M ≫ g) :=
    funext fun g => (act x).naturality g
  rw [← eq]
  exact ((isIso_iff_yoneda_map_bijective _).mp this _).comp
    ((Functor.FullyFaithful.ofFullyFaithful (tensorLeft D)).map_bijective M Y)

lemma adjLocal (M : C) {G : C ⥤ C} (a : tensorRight M ⊣ G)
    (Y : C) (h : Local x Y) : Local x (G.obj Y) := by
  apply byTests x
  intro Z
  apply (adjBij a _ _).mp
  change Function.Bijective (fun f : Z ⊗ M ⟶ Y => scalar x Z ▷ M ≫ f)
  rw [assocAct]
  simpa only [Function.comp_def, Category.assoc] using (preIso (α_ D Z M).hom Y).comp (tests x Y h (Z ⊗ M))

lemma universal (h : ∀ Y, Local x Y → Function.Bijective (fun f : B ⟶ Y => i ≫ f))
    (M : C) [ (tensorLeft M).IsLeftAdjoint] (Y : C) (hy : Local x Y) :
    Function.Bijective (fun f : B ⊗ M ⟶ Y => StructuredInversionSpec.insert i M ≫ f) := by
  have := Functor.isLeftAdjoint_of_iso (tensorLeftIsoTensorRight M)
  let a := Adjunction.ofIsLeftAdjoint (tensorRight M)
  have k := (adjBij a i Y).mpr (h _ (adjLocal x M a Y hy))
  change Function.Bijective (fun g : B ⊗ M ⟶ Y => i ▷ M ≫ g) at k
  simpa only [Function.comp_def,StructuredInversionSpec.insert,Category.assoc] using
    (preIso (λ_ M).inv Y).comp k

lemma markedRight {X Y : C} (f : X ⟶ Y) (Z : C) (h : IsIso (B ◁ f)) :
    IsIso (B ◁ (f ▷ Z)) := by
  rw [whisker_assoc_symm]
  infer_instance

lemma markedLeft {X Y : C} (f : X ⟶ Y) (Z : C) (h : IsIso (B ◁ f)) :
    IsIso (B ◁ (Z ◁ f)) := by
  have eq : Z ◁ f = (β_ Z X).hom ≫ f ▷ Z ≫ (β_ Z Y).inv := by
    rw [← braiding_naturality_right_assoc]; simp
  rw [eq,whiskerLeft_comp,whiskerLeft_comp]
  have := markedRight f Z h
  infer_instance

lemma markedTensor {X Y Z T : C} (f : X ⟶ Y) (g : Z ⟶ T)
    (h : IsIso (B ◁ f)) (k : IsIso (B ◁ g)) : IsIso (B ◁ (f ⊗ₘ g)) := by
  rw [MonoidalCategory.tensorHom_def,whiskerLeft_comp]
  have := markedRight f Z h
  have := markedLeft g Y k
  infer_instance

local notation "ins" => StructuredInversionSpec.insert
lemma isoUniversal {M N : C} (f : M ⟶ N) (a : Local x M) (b : Local x N)
    (h : ∀ Y, Local x Y → Function.Bijective (fun g : N ⟶ Y => f ≫ g)) : IsIso f := by
  obtain ⟨g,hg⟩ := (h M a).2 (𝟙 M)
  change f ≫ g = _ at hg
  exact ⟨g,hg,(h N b).1 (by simp [← Category.assoc,hg])⟩

lemma markedIns (hb : IsIso (ins i B)) (M : C) : IsIso (B ◁ ins i M) := by
  change IsIso ((λ_ B).inv ≫ i ▷ B) at hb
  have h : IsIso (i ▷ B) := IsIso.of_isIso_comp_left (λ_ B).inv _
  have h' : IsIso (B ◁ i) := by
    have hi : IsIso ((ρ_ B).inv ≫ B ◁ i) := by rw [← flip]; unfold StructuredInversionSpec.insert; infer_instance
    exact IsIso.of_isIso_comp_left (ρ_ B).inv _
  unfold StructuredInversionSpec.insert
  rw [whiskerLeft_comp]
  have := markedRight i M h'
  infer_instance

lemma smash [∀ M : C, (tensorLeft M).IsLeftAdjoint]
    (b : Local x B) (h : ∀ Y, Local x Y → Function.Bijective (fun f : B ⟶ Y => i ≫ f)) :
    Smashing x i := by
  have u := fun M => universal x i h M
  have l := tensorLocal x B
  have a := fun M (m : Local x M) => isoUniversal x (ins i M) m (l M b) (u M)
  have hb := a B b
  refine ⟨fun M => l M b,u,a,flip i,fun M N => markedTensor _ _ (markedIns i hb M)
    (markedIns i hb N),tensorLocal x,⟨hb,?_⟩,?_⟩
  · apply (h _ (l B b)).1
    dsimp [StructuredInversionSpec.insert]
    rw [← Category.assoc,← Category.assoc i,rightUnitor_inv_naturality,leftUnitor_inv_naturality]
    rw [Category.assoc,Category.assoc,whisker_exchange]
    congr 1; monoidal
  · intro M m f hf
    rw [← flip, Category.assoc,SymmetricCategory.symmetry_assoc,hf]

lemma assocMul (h : IsIso (ins i B)) (M : C) (m : IsIso (ins i M)) :
    inv (ins i B) ▷ M ≫ inv (ins i M) =
      (α_ B B M).hom ≫ B ◁ inv (ins i M) ≫ inv (ins i M) := by
  apply (cancel_epi (ins i B ▷ M)).mp
  rw [← Category.assoc,← comp_whiskerRight,IsIso.hom_inv_id,id_whiskerRight,Category.id_comp,
    ← Category.assoc,insTensor]
  change _ = (addUnit i).app _ ≫ (tensorLeft B).map (inv (ins i M)) ≫ _
  rw [← Category.assoc,← (addUnit i).naturality]
  change _ = (inv (ins i M) ≫ ins i M) ≫ _
  simp

lemma unitMul (M : C) (h : IsIso (ins i M)) : i ▷ M ≫ inv (ins i M) = (λ_ M).hom := by
  apply (cancel_epi (λ_ M).inv).mp
  rw [← Category.assoc,Iso.inv_hom_id]
  exact IsIso.hom_inv_id (ins i M)

@[instance_reducible] def algebra (h : Smashing x i) : MonObj B :=
  letI := h.multiplication.1
  { one := i
    mul := inv (ins i B)
    one_mul := unitMul i B inferInstance
    mul_one := by
      apply (cancel_epi (ρ_ B).inv).mp
      rw [← Category.assoc,← h.multiplication.2,IsIso.hom_inv_id,Iso.inv_hom_id]
    mul_assoc := assocMul i inferInstance B inferInstance }

lemma commutative (h : Smashing x i) : letI := algebra x i h; IsCommMonObj B := by
  let := algebra x i h
  have := h.multiplication.1
  constructor
  apply (cancel_epi (ins i B)).mp
  rw [← Category.assoc,flip,← h.multiplication.2]

@[instance_reducible] def moduleAction (h : Smashing x i) (M : C) (hm : Local x M) :
    letI := algebra x i h; ModObj B M :=
  letI := algebra x i h
  letI := h.multiplication.1
  letI := h.action M hm
  { smul := inv (ins i M)
    one_smul := unitMul i M inferInstance
    mul_smul := assocMul i inferInstance M inferInstance }

section
variable {K : Type*} [Category* K] [MonoidalCategory K] [SymmetricCategory K]
    (Q : K ⥤ C) [Q.Monoidal] {A : K} (j : 𝟙_ K ⟶ A) (b : Q.obj A ≅ B)

def comparison : tensorLeft A ⋙ Q ≅ Q ⋙ tensorLeft B :=
  NatIso.ofComponents (fun M => (Functor.Monoidal.μIso Q A M).symm ≪≫ whiskerRightIso b (Q.obj M))
    (by
      intro M N f
      simp only [Functor.comp_map,Iso.symm_hom,Functor.Monoidal.μIso_inv,Iso.trans_hom,whiskerRightIso_hom]
      change Q.map (A ◁ f) ≫ _ ≫ b.hom ▷ Q.obj N = (_ ≫ b.hom ▷ Q.obj M) ≫ B ◁ Q.map f
      rw [← Functor.OplaxMonoidal.δ_natural_right_assoc,Category.assoc,whisker_exchange])

lemma compat (eq : Functor.LaxMonoidal.ε Q ≫ Q.map j ≫ b.hom = i) (M : K) :
    Q.map ((addUnit j).app M) ≫ (comparison Q b).hom.app M = ins i (Q.obj M) := by
  change Q.map ((λ_ M).inv ≫ j ▷ M) ≫ Functor.OplaxMonoidal.δ Q A M ≫ b.hom ▷ Q.obj M = _
  rw [Q.map_comp,Category.assoc,← Functor.OplaxMonoidal.δ_natural_left_assoc,
    Functor.Monoidal.map_leftUnitor_inv,← eq]
  simp [StructuredInversionSpec.insert,comp_whiskerRight]

lemma presentation (s : Smashing x i) (eq : Functor.LaxMonoidal.ε Q ≫ Q.map j ≫ b.hom = i) :
    Nonempty (Presentation x Q i) := by
  let c := comparison Q b
  have e := compat i Q j b eq
  refine ⟨{
    marked := fun _ _ f => IsIso (B ◁ Q.map f)
    test := fun _ => Iff.rfl
    extendsWeak := fun _ h => by infer_instance
    tensor := ?_
    E := tensorLeft A
    e := addUnit j
    compare := c
    compat := e
    lands := fun M => transport x (c.app M).symm (s.lands _)
    sends := ?_
    retracts := ?_
    fixes := ?_ }⟩
  · intro X Y Z T f g hf hg
    rw [Functor.Monoidal.map_tensor,whiskerLeft_comp,whiskerLeft_comp]
    have := markedTensor (B := B) (Q.map f) (Q.map g) hf hg
    infer_instance
  · intro X Y f h
    have k : IsIso ((Q ⋙ tensorLeft B).map f) := h
    have : IsIso ((tensorLeft A ⋙ Q).map f ≫ c.hom.app Y) := by
      rw [c.hom.naturality]; infer_instance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ ((tensorLeft A ⋙ Q).map f) (c.hom.app Y) inferInstance this
  · intro X
    have h := markedIns i s.multiplication.1 (Q.obj X)
    rw [← e,whiskerLeft_comp] at h
    exact IsIso.of_isIso_comp_right _ (B ◁ (comparison Q b).hom.app X)
  · intro X h
    have k := s.action _ h
    rw [← e] at k
    exact IsIso.of_isIso_comp_right _ ((comparison Q b).hom.app X)
end


lemma model {K : Type*} [Category* K] [ModelCategory K] [MonoidalCategory K]
    [SymmetricCategory K] [(cofibrantObjects K).IsMonoidal]
    (Q : K ⥤ C) [Q.IsLocalization (weakEquivalences K)] [(CofibrantObject.ι ⋙ Q).Braided]
    (s : Smashing x i) : Nonempty (Presentation x (CofibrantObject.ι ⋙ Q) i) := by
  let P := BifibrantObject.ι ⋙ Q
  let := Localization.essSurj P (weakEquivalences (BifibrantObject K))
  let Y := P.objPreimage B
  let b : Q.obj Y.obj ≅ B := P.objObjPreimageIso B
  let F := CofibrantObject.ι ⋙ Q
  let U := 𝟙_ (CofibrantObject K)
  let e := Functor.Monoidal.εIso F
  obtain ⟨g,hg⟩ := map_surjective_of_isLocalization Q U.obj Y.obj (e.inv ≫ i ≫ b.inv)
  let j : U ⟶ CofibrantObject.mk Y.obj := ObjectProperty.homMk g
  refine presentation x i F j b s ?_
  change e.hom ≫ Q.map g ≫ b.hom = i
  rw [hg]; simp
end

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : C} (x : D ⟶ 𝟙_ C) {T : C ⥤ C} (ad : tensorLeft D ⊣ T)

lemma diagonal (h : (β_ D D).hom = 𝟙 _) (M : C) :
    (tensorLeft D).map (scalar x M) = scalar x (D ⊗ M) := by
  have k : scalar x D = D ◁ x ≫ (ρ_ D).hom := by
    unfold scalar
    rw [← braiding_rightUnitor,braiding_naturality_left_assoc,h,Category.id_comp]
  apply (cancel_epi (α_ D D M).hom).mp
  change _ ≫ D ◁ scalar x M = _
  rw [← assocAct,k,comp_whiskerRight]
  unfold scalar
  rw [whiskerLeft_comp,← associator_naturality_middle_assoc,MonoidalCategory.triangle]

def mate : 𝟭 C ⟶ T where
  app M := ad.homEquiv _ _ (scalar x M)
  naturality M N f := by
    change f ≫ ad.homEquiv _ _ (scalar x N) = ad.homEquiv _ _ (scalar x M) ≫ T.map f
    rw [← ad.homEquiv_naturality_left,← ad.homEquiv_naturality_right]
    exact congrArg _ ((act x).naturality f)

lemma evaluate (M : C) :
    (tensorLeft D).map ((mate x ad).app M) ≫ ad.counit.app M = scalar x M :=
  (ad.homEquiv _ _).symm_apply_apply (scalar x M)

variable [(tensorLeft D).IsEquivalence] [T.IsEquivalence]

lemma central (h : (β_ D D).hom = 𝟙 _) (M : C) :
    T.map ((mate x ad).app M) = (mate x ad).app (T.obj M) := by
  let F := tensorLeft D
  apply F.map_injective
  apply (cancel_mono (ad.counit.app (T.obj M))).mp
  rw [evaluate]
  change (T ⋙ F).map ((mate x ad).app M) ≫ _ = _
  rw [ad.counit.naturality]
  apply F.map_injective
  apply (cancel_mono (ad.counit.app M)).mp
  change F.map (ad.counit.app M ≫ (mate x ad).app M) ≫ _ = _
  rw [F.map_comp,Category.assoc,evaluate]
  exact ((act x).naturality (ad.counit.app M)).trans
    (congrArg (fun f => f ≫ ad.counit.app M) (diagonal x h (T.obj M)).symm)

lemma local_iff (M : C) : IsIso ((mate x ad).app M) ↔ Local x M := by
  constructor
  · intro h
    unfold Local
    rw [← evaluate x ad]; infer_instance
  · intro h
    have : IsIso (scalar x M) := h
    change IsIso (ad.unit.app M ≫ T.map (scalar x M))
    infer_instance
end


section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] (P : ℤ → C) (p : ∀ i j, P (i+j) ≅ P i ⊗ P j)
  (d : ℤ) (x : P d ⟶ 𝟙_ C) {T : C ⥤ C} (ad : tensorLeft (P d) ⊣ T)
  [(tensorLeft (P d)).Additive] [T.Additive] (M : C)

def reindex {X Y Z : C} (e : X ≅ Y) : (X ⟶ Z) ≃+ (Y ⟶ Z) where
  toFun f := e.inv ≫ f
  invFun f := e.hom ≫ f
  left_inv := by intro; simp
  right_inv := by intro; simp
  map_add' := by intros; simp [Preadditive.comp_add]

def coordinates : ∀ (n : ℕ) (j : ℤ), (P (deg d j n) ⟶ M) ≃+ (P j ⟶ stage T M n)
  | 0, _ => AddEquiv.refl _
  | n+1, j => (coordinates n (d+j)).trans
      ((reindex (p d j)).trans (ad.homAddEquiv (P j) (stage T M n)))

lemma degree_step (n : ℕ) (j : ℤ) : deg d j (n+1) = d + deg d j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => exact ih (d+j)

lemma degree_formula (n : ℕ) (j : ℤ) : deg d j n = j + n*d := by
  induction n generalizing j with
  | zero => simp [StructuredInversionSpec.deg]
  | succ n ih => rw [degree_step,ih]; push_cast; ring

lemma coordinates_step (z : 𝟭 C ⟶ T) (hz : ∀ M, ad.homEquiv M M (scalar x M) = z.app M)
    (hc : ∀ M, T.map (z.app M) = z.app (T.obj M)) (n : ℕ) (j : ℤ)
    (y : P (deg d j n) ⟶ M) :
    coordinates P p d ad M n j y ≫ z.app (stage T M n) =
      coordinates P p d ad M (n+1) j (eqToHom (congrArg P (degree_step d n j)) ≫
        (p d _).hom ≫ (x ⊗ₘ y) ≫ (λ_ M).hom) := by
  induction n generalizing j with
  | zero =>
    change y ≫ z.app M = ad.homEquiv _ _ ((p d j).inv ≫ 𝟙 _ ≫ (p d j).hom ≫ (x ⊗ₘ y) ≫ (λ_ M).hom)
    rw [← hz,← ad.homEquiv_naturality_left,Category.id_comp,Iso.inv_hom_id_assoc]
    apply congrArg (ad.homEquiv (P j) M)
    change P d ◁ y ≫ x ▷ M ≫ _ = _
    rw [MonoidalCategory.tensorHom_def',Category.assoc]
  | succ n ih =>
    let g := coordinates P p d ad M n (d+j) y
    change ad.homEquiv _ _ ((p d j).inv ≫ g) ≫ z.app (T.obj (stage T M n)) =
      ad.homEquiv _ _ ((p d j).inv ≫ coordinates P p d ad M (n+1) (d+j)
        (eqToHom (congrArg P (degree_step d n (d+j))) ≫ (p d _).hom ≫ (x ⊗ₘ y) ≫ (λ_ M).hom))
    rw [← hc, ← ad.homEquiv_naturality_right,Category.assoc,← ih]
    rfl
end


section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] (S : ℤ → (C ≌ C)) (P : ℤ → C)
  (u₀ : (S 0).functor ≅ 𝟭 C)
  (comp : ∀ i j, (S (i+j)).functor ≅ (S i).functor ⋙ (S j).functor)
  (ten : ∀ n, (S n).functor ≅ tensorLeft (P n))

def shiftAdj (n : ℤ) : tensorLeft (P n) ⊣ (S (-n)).functor :=
  let c := fun i j (h : i+j = 0) => (comp i j).symm ≪≫
    eqToIso (congrArg (fun k => (S k).functor) h) ≪≫ u₀
  (CategoryTheory.Equivalence.mk (S n).functor (S (-n)).functor
    (c n (-n) (add_neg_cancel n)).symm (c (-n) n (neg_add_cancel n))).toAdjunction.ofNatIsoLeft (ten n)

include u₀ comp ten in
lemma loop {D : C} (x : D ⟶ 𝟙_ C) (Y : C) (h : Local x Y) :
    Local x ((S 1).inverse.obj Y) := by
  let a := (S 1).toAdjunction.ofNatIsoLeft (ten 1)
  let e := (shiftAdj S P u₀ comp ten 1).rightAdjointUniq a
  exact transport x ((β_ Y (P (-1))) ≪≫ (ten (-1)).symm.app Y ≪≫ e.app Y)
    (tensorLocal x Y _ h)

lemma matchUniversal {D M B N : C} (x : D ⟶ 𝟙_ C) (i : M ⟶ B) (j : M ⟶ N)
    (hb : Local x B) (hn : Local x N)
    (u : ∀ Y, Local x Y → Function.Bijective (fun f : B ⟶ Y => i ≫ f))
    (v : ∀ Y, Local x Y → Function.Bijective (fun f : N ⟶ Y => j ≫ f)) :
    ∃ e : B ≅ N, i ≫ e.hom = j := by
  obtain ⟨f,hf⟩ := (u N hn).2 j
  obtain ⟨g,hg⟩ := (v B hb).2 i
  change i ≫ f = j at hf
  change j ≫ g = i at hg
  exact ⟨⟨f,g,(u B hb).1 (by simp [← Category.assoc,hf,hg]),
    (v N hn).1 (by simp [← Category.assoc,hf,hg])⟩,hf⟩
end

lemma evenBraid {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {E : Type*} [Category* E] [MonoidalCategory E] [SymmetricCategory E]
    (F : C ⥤ E) [F.Braided] (X : C) (h : (β_ X X).hom = 𝟙 _) :
    (β_ (F.obj X) (F.obj X)).hom = 𝟙 _ := by
  have w := Functor.map_braiding F X X
  rw [h,F.map_id] at w
  apply (cancel_epi (Functor.OplaxMonoidal.δ F X X)).mp
  apply (cancel_mono (Functor.LaxMonoidal.μ F X X)).mp
  rw [Category.assoc,← w]; simp

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Preadditive H.{u}]
  (V : C ⥤ H.{u}) (S : ℤ → (C ≌ C)) (P : ℤ → C)
  (p : ∀ i j, P (i+j) ≅ P i ⊗ P j)
  (u₀ : (S 0).functor ≅ 𝟭 C)
  (comp : ∀ i j, (S (i+j)).functor ≅ (S i).functor ⋙ (S j).functor)
  (ten : ∀ n, (S n).functor ≅ tensorLeft (P n))
  (add : ∀ n, (S n).functor.Additive)
  (tel : telescopes V S) (ip : inversion V)
  (rep : ∀ j, ∃ G : H.{u} ⥤ AddCommGrpCat.{u},
    Nonempty (L ⋙ G ≅ Sequential.stableGroupFunctor j) ∧
    ∃ r : ∀ Y, (P j ⟶ Y) ≃+ G.obj (V.obj Y),
      ∀ {X Y} (f : X ⟶ Y) y, r Y (y ≫ f) = G.map (V.map f) (r X y))

include u₀ comp ten add tel ip rep in
lemma localTower (d : ℤ) (x : P d ⟶ 𝟙_ C)
    (ad : tensorLeft (P d) ⊣ (S (-d)).functor)
    (z : 𝟭 C ⟶ (S (-d)).functor)
    (hz : ∀ M, ad.homEquiv M M (scalar x M) = z.app M)
    (hc : ∀ M, (S (-d)).functor.map (z.app M) = z.app ((S (-d)).functor.obj M))
    (M : C) :
    ∃ c : Cocone (tower.{u} z M), exactTel (S 1).inverse c ∧ Tel _ (V.mapCocone c) ∧
      Groups V P p d x M z c ∧ Local x c.pt ∧ ∀ Y, Local x Y →
        Function.Bijective (fun f : c.pt ⟶ Y => c.ι.app ⟨0⟩ ≫ f) := by
  have := Functor.isEquivalence_of_iso (ten d)
  have := add d
  have := Functor.additive_of_iso (ten d)
  have := add (-d)
  have iff (Y : C) : IsIso (z.app Y) ↔ Local x Y := by
    rw [← hz]
    exact local_iff x ad Y
  obtain ⟨c,ht,hv,hs⟩ := tel (tower z M)
  obtain ⟨l,k,col⟩ := ip _ (S 1).inverse z hc
    (fun Y h => (iff _).2 (loop S P u₀ comp ten x Y ((iff Y).1 h)))
    M c ht hv (hs (-d))
  refine ⟨c,ht,hv,?_,(iff _).1 l,fun Y h => k Y ((iff Y).2 h)⟩
  intro j
  obtain ⟨G,⟨a⟩,r,hr⟩ := rep j
  obtain ⟨G',⟨a'⟩,⟨t⟩⟩ := col j
  let : L.{u}.IsLocalization convenientStableEquivalence :=
    inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)
  let e : G' ≅ G := Localization.liftNatIso L convenientStableEquivalence
    (L ⋙ G') (L ⋙ G) _ _ (a' ≪≫ a.symm)
  refine ⟨G,⟨a⟩,⟨IsColimit.mapCoconeEquiv (Functor.isoWhiskerLeft V e) t⟩,r,
    fun n => coordinates P p d ad M n j,hr,fun _ => rfl,?_⟩
  exact fun n y => coordinates_step P p d x ad M z hz hc n j y

lemma products {B D R₀ : C} [(tensorLeft D).IsEquivalence] (x : D ⟶ 𝟙_ C) (a : R₀ ≅ 𝟙_ C) (j : R₀ ⟶ B)
    (h : Smashing x (a.inv ≫ j)) :
    ∃ (_ : MonObj B), IsCommMonObj B ∧ η[B] = a.inv ≫ j ∧ IsIso μ[B] ∧
      ∀ M, Local x M → ∃ (_ : ModObj B M), ∀ (k l : ℤ) (f : P k ⟶ R₀) (g : P l ⟶ M),
        (p k l).hom ≫ ((f ≫ j) ⊗ₘ g) ≫ γ[B,M] =
        (p k l).hom ≫ (f ⊗ₘ g) ≫ a.hom ▷ M ≫ (λ_ M).hom := by
  let i := a.inv ≫ j
  let := algebra x i h
  have := h.multiplication.1
  refine ⟨algebra x i h,commutative x i h,rfl,?_,?_⟩
  · change IsIso (inv (StructuredInversionSpec.insert (a.inv ≫ j) B))
    infer_instance
  intro M hm
  let := moduleAction x i h M hm
  refine ⟨moduleAction x i h M hm,?_⟩
  intro k l f g
  have eq : i ▷ M ≫ γ[B,M] = (λ_ M).hom := unitMul i M (h.action M hm)
  have eq' : j ▷ M ≫ γ[B,M] = a.hom ▷ M ≫ (λ_ M).hom := by
    rw [← eq,← Category.assoc,← comp_whiskerRight]
    simp [i]
  rw [MonoidalCategory.tensorHom_def',comp_whiskerRight,Category.assoc,Category.assoc,eq',
    MonoidalCategory.tensorHom_def',Category.assoc]
end

set_option maxHeartbeats 3500000 in
theorem localize : StructuredInversionSpec.Expected.localize.{u} := by
  intro m t b cl co day s₀ h₀ h₁ hd he hc A ma ca mc hf hw tm bm cm rel
    tl bl br F V adj v left ip
  obtain ⟨pl,ph,s,⟨S⟩⟩ := ModuleStability.stable day s₀ h₀ h₁ hd he hc A hf hw rel F V adj v
  obtain ⟨th,bh,ch,bf,⟨a⟩⟩ := S.action
  refine ⟨pl,ph,s,S,th,bh,ch,bf,a,?_⟩
  let P := fun j => F.obj (ModuleStabilitySpec.sphere s j)
  let p := fun i j => F.mapIso (a.prod i j) ≪≫ (Functor.Monoidal.μIso F _ _).symm
  have := S.additive
  have := adj.left_adjoint_additive
  have rep : ∀ j, ∃ G : H.{u} ⥤ AddCommGrpCat.{u},
      Nonempty (L ⋙ G ≅ Sequential.stableGroupFunctor j) ∧
      ∃ r : ∀ Y, (P j ⟶ Y) ≃+ G.obj (V.obj Y),
        ∀ {X Y} (f : X ⟶ Y) y, r Y (y ≫ f) = G.map (V.map f) (r X y) := by
    intro j
    obtain ⟨G,k,r,h⟩ := S.homotopy j
    refine ⟨G,k,fun Y => (adj.homAddEquiv (ModuleStabilitySpec.sphere s j) Y).trans (r (V.obj Y)),?_⟩
    intro X Y f y
    change r _ (adj.homEquiv _ Y (y ≫ f)) = G.map (V.map f) (r _ (adj.homEquiv _ X y))
    rw [adj.homEquiv_naturality_right,h]
  intro d even y
  let x := y ≫ a.unit.hom
  have sign : (β_ (ModuleStabilitySpec.sphere s d) (ModuleStabilitySpec.sphere s d)).hom = 𝟙 _ := by
    apply (cancel_epi (a.prod d d).hom).mp
    rw [a.sign,ite_eq_left (even.mul_right d)]
    simp
  have diag : (β_ (P d) (P d)).hom = 𝟙 _ := evenBraid F _ sign
  have eqv : (tensorLeft (P d)).IsEquivalence := Functor.isEquivalence_of_iso (S.tensor d)
  let ad := shiftAdj S.shifts P S.zero S.compose S.tensor d
  let z := mate x ad
  have hz : ∀ M, ad.homEquiv M M (scalar x M) = z.app M := fun _ => rfl
  have cent := central x ad diag
  have build := localTower V S.shifts P p S.zero S.compose S.tensor S.shift_add S.telescope
    ip rep d x ad z hz cent
  obtain ⟨c,ht,hv,hg,hb,u⟩ := build (R A)
  let i := a.unit.inv ≫ c.ι.app ⟨0⟩
  have sm : Smashing x i := by
    apply smash x i hb
    intro Y hy
    have k := (preIso a.unit.inv Y).comp (u Y hy)
    simp only [Function.comp_def] at k
    unfold i
    simp only [Category.assoc]
    exact k
  have loc := ModuleCofiberTriangles.FreeComparison.moduleLocalization he A hw
  refine ⟨ad,z,hz,cent,c,ht,hv,hg,products P p x a.unit _ sm,sm,model x i (W A).Q sm,?_⟩
  intro M
  obtain ⟨t,h₁,h₂,h₃,h₄,h₅⟩ := build M
  exact ⟨t,h₁,h₂,h₃,matchUniversal x _ _ h₄ (sm.lands M) h₅ (sm.universal M)⟩


section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]
    {D B : C} {x : D ⟶ 𝟙_ C} {i : 𝟙_ C ⟶ B}
    {K : Type*} [Category* K] [MonoidalCategory K] [SymmetricCategory K]
    {Q : K ⥤ C} [Q.Monoidal]

/-- The commutative algebra in the relative model is the actual tensor unit.
Its local representative has the prescribed map from the old unit. -/
theorem structuredUnit (p : Presentation x Q i) :
    IsCommMonObj (𝟙_ K) ∧ p.marked (p.e.app (𝟙_ K)) ∧
    ∃ e : Q.obj (p.E.obj (𝟙_ K)) ≅ B,
      Functor.LaxMonoidal.ε Q ≫ Q.map (p.e.app (𝟙_ K)) ≫ e.hom = i := by
  let a := Functor.Monoidal.εIso Q
  refine ⟨inferInstance,p.retracts _,(p.compare.app _) ≪≫
    (tensorLeft B).mapIso a.symm ≪≫ (ρ_ B),?_⟩
  change a.hom ≫ Q.map (p.e.app _) ≫ p.compare.hom.app _ ≫
    (tensorLeft B).map a.inv ≫ (ρ_ B).hom = _
  rw [← Category.assoc (Q.map _),p.compat]
  change a.hom ≫ (addUnit i).app _ ≫ _ ≫ _ = _
  rw [← Category.assoc ((addUnit i).app _),← (addUnit i).naturality]
  change a.hom ≫ (a.inv ≫ StructuredInversionSpec.insert i (𝟙_ C)) ≫ _ = _
  simp [StructuredInversionSpec.insert,unitors_inv_equal]

/-- On local representatives the two markings agree. -/
theorem localMarking (p : Presentation x Q i) {X Y : K}
    (f : X ⟶ Y) (hx : Local x (Q.obj X)) (hy : Local x (Q.obj Y)) :
    p.marked f ↔ IsIso (Q.map f) := by
  refine ⟨fun h => ?_,p.extendsWeak f⟩
  have := p.fixes _ hx
  have := p.fixes _ hy
  have := p.sends f h
  have k : IsIso (Q.map f ≫ Q.map (p.e.app Y)) := by
    rw [← Q.map_comp,show f ≫ p.e.app Y = p.e.app X ≫ p.E.map f from p.e.naturality f,
      Q.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Q.map (p.e.app Y))


/-- All maps between local objects are linear for the extended actions. -/
theorem linear [MonObj B] (h : Smashing x η[B]) {M N : C} [ModObj B M] [ModObj B N]
    (hm : Local x M) (f : M ⟶ N) : B ◁ f ≫ γ[B,N] = γ[B,M] ≫ f := by
  have := h.action M hm
  apply (cancel_epi (StructuredInversionSpec.insert η[B] M)).mp
  unfold StructuredInversionSpec.insert
  rw [Category.assoc,← whisker_exchange_assoc,ModObj.one_smul_self,
    Category.assoc,ModObj.one_smul_self_assoc,leftUnitor_naturality]

/-- The two maps of the balanced pair already coincide for local modules.
Thus the ordinary derived A-tensor represents the balanced tensor here. -/
theorem balanced [MonObj B] (h : Smashing x η[B]) (M N : C) [ModObj B M] [ModObj B N]
    (hm : Local x M) :
    ((β_ M B).hom ≫ γ[B,M]) ▷ N = (α_ M B N).hom ≫ M ◁ γ[B,N] := by
  have := h.action M hm
  have k : IsIso ((ρ_ M).inv ≫ M ◁ η[B]) := by rw [← h.central]; infer_instance
  have : IsIso (M ◁ η[B]) := IsIso.of_isIso_comp_left (ρ_ M).inv _
  apply (cancel_epi ((M ◁ η[B]) ▷ N)).mp
  rw [← comp_whiskerRight,braiding_naturality_right_assoc,ModObj.one_smul_self,
    braiding_leftUnitor,associator_naturality_middle_assoc,← whiskerLeft_comp,
    ModObj.one_smul_self,MonoidalCategory.triangle]
theorem regularAction [MonObj B] [ModObj B B] (h : Smashing x η[B]) :
    γ[B,B] = μ[B] := by
  have := h.multiplication.1
  apply (cancel_epi (StructuredInversionSpec.insert η[B] B)).mp
  unfold StructuredInversionSpec.insert
  rw [Category.assoc,Category.assoc,ModObj.one_smul_self,MonObj.one_mul]

/-- Bijectivity in each degree, including negative degrees and degree zero. -/
theorem multiplyBijective [(tensorLeft D).IsEquivalence] {M : C} (h : Local x M)
    {X Y : C} (e : Y ≅ D ⊗ X) :
    Function.Bijective (fun f : X ⟶ M => e.hom ≫ (x ⊗ₘ f) ≫ (λ_ M).hom) := by
  have a := (preIso e.hom M).comp (tests x M h X)
  simpa only [Function.comp_def, scalar,MonoidalCategory.tensorHom_def,
    Category.assoc,leftUnitor_naturality] using a
end
end IndexGeometry.TOP05.StructuredInversion

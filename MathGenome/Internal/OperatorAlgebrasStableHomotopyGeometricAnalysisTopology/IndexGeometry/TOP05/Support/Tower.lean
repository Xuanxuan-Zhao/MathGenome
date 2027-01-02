import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.CategoryTheory.Preadditive.Transfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Tower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ExactCouple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TowerSpheres
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TowerRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TowerBoundary
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs AdvancedHomologicalAlgebra
namespace IndexGeometry.TOP05.Tower
open TheoriesSpec AdamsSpec IndexGeometry.TOP05.Sequential Couples TowerSpec
open private onSequential from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams
universe u
set_option maxHeartbeats 1200000

open TowerRealization.FilteredSmash (exactPairOfExact positive matchTriangle closedSmash cofRepresentative)

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X : Ho.{u}} (D : Resolution F X)

private instance negative (F : Fiber P R) (X : Ho.{u}) (s : ℕ) (n : ℤ) :
    Subsingleton (term F X (.negSucc s) n) := inferInstanceAs (Subsingleton (ULift.{u} (Fin 1)))

private lemma negIso (s : ℕ) (n : ℤ) : IsIso (lower D (.negSucc s) n) := by
  unfold lower
  dsimp
  infer_instance

theorem construction : TowerSpec.construction.{u} := by
  intro P E R F X D
  obtain ⟨hs,hseq,_⟩ := StableCones.exactness.{u}
  have cones (s : ℕ) : Nonempty (Cone P (step F X s (D.localStage s))
      (insert P R (stage F X s))) := by
    obtain ⟨U,V,w,a,b,c,l,r⟩ := D.triangles s
    exact ⟨⟨U,V,w,a,b,c,l,r⟩⟩
  let M : Models D := ⟨hs,onSequential P,fun s => (cones s).some⟩
  have pos (s : ℕ) (n : ℤ) := positive M s n (hseq _)
  have laws : Laws M := by
    constructor
    · intro p n
      cases p with
      | ofNat s => exact exactPairOfExact _ _ (Adams.triangleExact (D.triangles s) (-n))
      | negSucc s =>
        apply exactPairOfExact
        intro x
        exact iff_of_true (Subsingleton.elim _ _)
          (((ConcreteCategory.isIso_iff_bijective _).mp (negIso D s n)).2 x)
    · intro p n
      cases p with
      | ofNat s => exact (pos s n).1
      | negSucc s =>
        apply exactPairOfExact
        intro x
        rw [Subsingleton.elim x 0]
        exact iff_of_true (map_zero _) ⟨0,map_zero _⟩
    · intro p n
      cases p with
      | ofNat s => exact (pos s n).2
      | negSucc s =>
        apply exactPairOfExact
        intro x
        constructor
        · intro hx
          have inj := ((ConcreteCategory.isIso_iff_bijective _).mp (negIso D s (n+1))).1
          exact ⟨0,(map_zero _).trans (inj (hx.trans (map_zero _).symm)).symm⟩
        · rintro ⟨y,rfl⟩
          rw [Subsingleton.elim y 0,map_zero,map_zero]
  exact ⟨M,laws,(prove_construction (couple M laws)).2.2⟩

private def initial {C : Couple.{u}} (S : Sequence C) (p n : ℤ) :
    C.E p n ≃+ (S.page 0 p n).G := by
  let Q := S.page 0 p n
  let f : C.E p n →+ Q.G :=
    { toFun := fun x => Q.cls x (S.initial p n x).1
      map_zero' := (Q.zero _ _).mpr ((S.initial p n 0).2.mpr rfl)
      map_add' := by
        intro x y
        exact (Q.plus x y (S.initial p n x).1 (S.initial p n y).1).choose_spec }
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact sub_eq_zero.mp ((S.initial p n _).2.mp
      ((Q.eq x y (S.initial p n x).1 (S.initial p n y).1).mp h))
  · intro y
    obtain ⟨x,h,hx⟩ := Q.onto y
    exact ⟨x,hx⟩

theorem grading : TowerSpec.grading.{u} := by
  intro P E R F X D M h S s t
  constructor
  · have he : E₁ F X s t = (couple M h).E s (s-t) := by
      change group (layer F X s) (t-s) = group (layer F X s) (-(↑s-t))
      rw [neg_sub]
    exact ⟨(eqToIso he).addCommGroupIsoToAddEquiv.trans (initial S _ _)⟩
  · intro a
    dsimp [destination]
    exact ⟨by omega, by omega, fun x hx z hz => S.formula _ _ _ _ _ x hx z hz⟩
open MonoidalCategory
private lemma shiftLeft {C : Type*} [Category C] [MonoidalCategory C]
    {I U A B Z : C} (l : 𝟙_ C ⟶ U) (i : I ⟶ U)
    [IsIso (l ▷ A)] [IsIso (l ▷ Z)] (m : A ⊗ B ⟶ Z) :
    (α_ I A B).hom ≫ I ◁ m ≫ i ▷ Z ≫ inv (l ▷ Z) ≫ (λ_ Z).hom =
      (i ▷ A ≫ inv (l ▷ A) ≫ (λ_ A).hom) ▷ B ≫ m := by
  apply (cancel_mono ((λ_ Z).inv ≫ l ▷ Z)).mp
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc, IsIso.inv_hom_id, Category.comp_id,
    whisker_exchange, ← associator_naturality_left_assoc]
  rw [Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange,
    leftUnitor_tensor_inv_assoc, ← associator_naturality_left_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  simp

private lemma liftLeft {Z B : Ho.{u}} (H : Resolution F Z) (k : ℕ) :
    letI := P.derived
    ∀ (m : X ⊗ B ⟶ stage F Z k) (s : ℕ),
      ∃ w : stage F X s ⊗ B ⟶ stage F Z (k+s),
        w ≫ toInput H (k+s) = toInput D s ▷ B ≫ m ≫ toInput H k := by
  letI := P.derived
  intro m s
  induction s with
  | zero => exact ⟨m, by erw [show toInput D 0 = 𝟙 X from rfl, id_whiskerRight, Category.id_comp]; rfl⟩
  | succ s ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨(α_ F.I (stage F X s) B).hom ≫ F.I ◁ w, ?_⟩
    erw [show toInput H (k+s+1) = step F Z (k+s) (H.localStage _) ≫ toInput H (k+s) from rfl,
      show toInput D (s+1) = step F X s (D.localStage _) ≫ toInput D s from rfl, ← Category.assoc,
      Category.assoc _ (F.I ◁ w)]
    unfold step right
    have h := @shiftLeft Ho _ P.derived F.I F.U (stage F X s) B (stage F Z (k+s)) F.loc F.i (D.localStage s) (H.localStage _) w
    erw [h, Category.assoc, hw, comp_whiskerRight (step F X s (D.localStage _)) (toInput D s), Category.assoc]
    rfl

theorem stageProduct : TowerSpec.stageProduct.{u} := by
  intro P E R F X Y Z D G H
  letI := P.derived
  letI := P.braiding
  intro m s t
  have hh := liftLeft G H 0 ((β_ Y X).hom ≫ m) t
  rw [zero_add] at hh
  obtain ⟨v,hv⟩ := hh
  obtain ⟨w,hw⟩ := liftLeft D H t ((β_ X (stage F Y t)).hom ≫ v) s
  rw [Nat.add_comm s t]
  refine ⟨w, ?_⟩
  erw [hw, Category.assoc, hv, show toInput H 0 = 𝟙 Z from rfl, Category.comp_id, MonoidalCategory.tensorHom_def]
  erw [← BraidedCategory.braiding_naturality_right_assoc X (toInput G t), SymmetricCategory.symmetry_assoc X Y]
  simp
theorem cofiber {A B : Ho.{u}} (P : Presentation.{u}) (f : A ⟶ B) :
    ∃ (C : Ho.{u}) (g : B ⟶ C), Triangle P f g := by
  let e := P.comparison
  obtain ⟨U,V,w,a,b,h⟩ := Triangles.strictRepresentative (e.inverse.map f)
  let x := (e.counitIso.app A).symm ≪≫ e.functor.mapIso a.symm
  let y := (e.counitIso.app B).symm ≪≫ e.functor.mapIso b
  refine ⟨(seq P).obj (convenientMappingCofiber w),
    y.hom ≫ (seq P).map (convenientCofiberInclusion w),
    U,V,w,x,y,Iso.refl _,?_,Category.comp_id _⟩
  change f ≫ e.counitIso.inv.app B ≫ e.functor.map b.hom =
    (e.counitIso.inv.app A ≫ e.functor.map a.inv) ≫ e.functor.map (TriangleSpec.L.map w)
  rw [h, Category.assoc, ← e.functor.map_comp, a.inv_hom_id_assoc,
    e.functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun z => z ≫ e.functor.map b.hom) (e.counitIso.inv.naturality f)
theorem cones : TowerSpec.cones.{u} := by
  intro P E R F X D
  choose Y q h using fun s => cofiber P (toInput D s)
  exact ⟨Y,q,h⟩


private lemma fullZero {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (G : C ⥤ D) [G.Full] (A B : C) :
    G.map (0 : A ⟶ B) = 0 := by
  calc
    _ = G.map ((0 : A ⟶ B) ≫ G.preimage (0 : G.obj B ⟶ G.obj B)) := by rw [Limits.zero_comp]
    _ = 0 := by rw [Functor.map_comp, Functor.map_preimage, Limits.comp_zero]

theorem comparison : TowerSpec.comparison.{u} := by
  intro P E R F X D T add B pr prod
  obtain ⟨d,hd,_⟩ := prod B (fun s => pr s - pr (s+1) ≫ T.down s)
  refine ⟨d,hd,?_⟩
  intro A i h
  obtain ⟨q,hq,_⟩ := prod X T.q
  have hz : q ≫ d = 0 := by
    apply (prod X (fun _ => 0)).unique
    · intro s
      rw [Category.assoc,hd,Preadditive.comp_sub,hq,← Category.assoc,hq,T.comm,sub_self]
    · intro s
      exact Limits.zero_comp
  obtain ⟨x,hx⟩ := TowerRealization.liftTriangle h q hz
  exact ⟨x,fun s => by rw [← Category.assoc,hx,hq]⟩

open CategoryTheory.Limits HomotopicalAlgebra
namespace TowerProducts
variable {C H : Type*} [Category* C] [ModelCategory C] [Category* H]
  (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]

lemma fibrantProduct (V : ℕ → C) [HasProduct V] [∀ n, IsFibrant (V n)] :
    IsFibrant (∏ᶜ V) := by
  unfold IsFibrant
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro A B i hi
  obtain ⟨_,_⟩ := (mem_trivialCofibrations_iff i).mp hi
  constructor
  intro f g sq
  have s (n : ℕ) : CommSq (f ≫ Pi.π V n) i (terminal.from (V n)) g := ⟨terminalIsTerminal.hom_ext _ _⟩
  refine ⟨⟨Pi.lift (fun n => (s n).lift), ?_, terminalIsTerminal.hom_ext _ _⟩⟩
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, Pi.lift_comp_π, CommSq.fac_left]

lemma localizedExt (V : ℕ → C) [HasProduct V] [∀ n, IsFibrant (V n)]
    (A : C) [IsCofibrant A] (f g : L.obj A ⟶ L.obj (∏ᶜ V))
    (h : ∀ n, f ≫ L.map (Pi.π V n) = g ≫ L.map (Pi.π V n)) : f = g := by
  have := fibrantProduct V
  obtain ⟨a,rfl⟩ := map_surjective_of_isLocalization L A _ f
  obtain ⟨b,rfl⟩ := map_surjective_of_isLocalization L A _ g
  obtain ⟨Q,hQ⟩ := Cylinder.exists_very_good A
  have t (n : ℕ) : LeftHomotopyRel (a ≫ Pi.π V n) (b ≫ Pi.π V n) :=
    (LeftHomotopyRel.iff_map_eq L A (V n)).mpr (by rw [Functor.map_comp,Functor.map_comp,h])
  let k (n : ℕ) := (t n).leftHomotopy Q
  apply (LeftHomotopyRel.iff_map_eq L A _).mp
  refine ⟨Q,⟨⟨Pi.lift (fun n => (k n).h), ?_, ?_⟩⟩⟩
  · apply Pi.hom_ext
    intro n
    rw [Category.assoc, Pi.lift_comp_π, (k n).h₀]
  · apply Pi.hom_ext
    intro n
    rw [Category.assoc, Pi.lift_comp_π, (k n).h₁]

include L in
lemma products [HasProducts.{0} C] [L.EssSurj] (Y : ℕ → H) :
    ∃ (B : H) (pr : ∀ n, B ⟶ Y n), ∀ (Z : H) (f : ∀ n, Z ⟶ Y n),
      ∃! g : Z ⟶ B, ∀ n, g ≫ pr n = f n := by
  have rep (n : ℕ) : ∃ V : C, IsFibrant V ∧ Nonempty (L.obj V ≅ Y n) := by
    obtain ⟨V,hV,i,_,hi⟩ := FibrantObject.HoCat.exists_resolution (L.objPreimage (Y n))
    have := Localization.inverts L (weakEquivalences C) i ((weakEquivalence_iff _).mp hi)
    exact ⟨V,hV,⟨(asIso (L.map i)).symm ≪≫ L.objObjPreimageIso _⟩⟩
  choose V hV e' using rep
  let e (n : ℕ) := (e' n).some
  refine ⟨L.obj (∏ᶜ V), fun n => L.map (Pi.π V n) ≫ (e n).hom, ?_⟩
  intro Z f
  obtain ⟨A,hA,p,_,hp⟩ := CofibrantObject.HoCat.exists_resolution (L.objPreimage Z)
  have := Localization.inverts L (weakEquivalences C) p ((weakEquivalence_iff _).mp hp)
  let a := asIso (L.map p) ≪≫ L.objObjPreimageIso Z
  choose k hk using fun n => map_surjective_of_isLocalization L A (V n)
    (a.hom ≫ f n ≫ (e n).inv)
  refine ⟨a.inv ≫ L.map (Pi.lift k), ?_, ?_⟩
  · intro n
    rw [Category.assoc, ← Category.assoc (L.map _), ← L.map_comp, Pi.lift_comp_π, hk]
    simp
  · intro g hg
    apply (cancel_epi a.hom).mp
    rw [a.hom_inv_id_assoc]
    apply localizedExt L V A
    intro n
    rw [← L.map_comp, Pi.lift_comp_π, hk, Category.assoc, ← hg n]
    simp
end TowerProducts

open OrthogonalComparison ConvolutionSpec

theorem products (P : Presentation.{u}) (Y : ℕ → Ho.{u}) :
    ∃ (B : Ho.{u}) (pr : ∀ n, B ⟶ Y n), ∀ (Z : Ho.{u}) (f : ∀ n, Z ⟶ Y n),
      ∃! g : Z ⟶ B, ∀ n, g ≫ pr n = f n := by
  letI := P.model
  haveI : HasLimitsOfSize.{u,u} Sp.{u} := LevelModel.orthLimits
  haveI : orthQ.{u}.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  haveI : orthQ.{u}.EssSurj := inferInstanceAs orthWeak.Q.EssSurj
  exact TowerProducts.products orthQ Y

section Rotation
open TriangleSpec Triangles JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs JointGeometry.StableExcision
open private reverseSuspendedSpectrum_isIso from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

private lemma suspendedRepresentative {B C : stableCategory.{u}} (g : B ⟶ C) :
    ∃ (U V : ConvenientSpectrum.{u}) (f : U ⟶ V)
      (b : L.obj (convenientSuspension U) ≅ B) (c : L.obj (convenientSuspension V) ≅ C),
      L.map (convenientSuspendedMap f) ≫ c.hom = b.hom ≫ g := by
  obtain ⟨e,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{u}
  obtain ⟨U,V,f,a,d,h⟩ := Triangles.strictRepresentative (e.inverse.map g)
  let b := e.functor.mapIso a ≪≫ e.counitIso.app B
  let c := e.functor.mapIso d.symm ≪≫ e.counitIso.app C
  have he : e.functor.map (L.map f) ≫ c.hom = b.hom ≫ g := by
    change e.functor.map (L.map f) ≫ e.functor.map d.inv ≫ e.counitIso.hom.app C =
      (e.functor.map a.hom ≫ e.counitIso.hom.app B) ≫ g
    rw [← Category.assoc, ← e.functor.map_comp, h, Category.assoc, Category.assoc,
      d.hom_inv_id, Category.comp_id, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (fun z => e.functor.map a.hom ≫ z) (e.counitIso.hom.naturality g)
  have hn : L.map (convenientSuspendedMap f) ≫ α.hom.app V =
      α.hom.app U ≫ e.functor.map (L.map f) := α.hom.naturality f
  refine ⟨U,V,f,α.app U ≪≫ b,α.app V ≪≫ c,?_⟩
  change L.map (convenientSuspendedMap f) ≫ α.hom.app V ≫ c.hom =
    (α.hom.app U ≫ b.hom) ≫ g
  erw [← Category.assoc, hn, Category.assoc, he, Category.assoc (α.hom.app U) b.hom]
  rfl

private def collapseIso {U V : ConvenientSpectrum.{u}} (f : U ⟶ V) :
    L.obj (raw (inc f)) ≅ L.obj (convenientSuspension U) :=
  have : IsIso (L.map (collapse f)) :=
    convenientStableEquivalence.Q_inverts _ (cofiberOfInclusion_stableEquivalence f.hom)
  asIso (L.map (collapse f))

private lemma asInclusion {B C : stableCategory.{u}} (g : B ⟶ C) :
    ∃ (U V : ConvenientSpectrum.{u}) (w : U ⟶ V)
      (b : L.obj V ≅ B) (c : L.obj (convenientMappingCofiber w) ≅ C),
      L.map (convenientCofiberInclusion w) ≫ c.hom = b.hom ≫ g := by
  obtain ⟨U,V,f,b,c,h⟩ := suspendedRepresentative g
  let w := inc (inc f)
  let r := Triangles.liftIso (A := convenientSuspension U) (B := convenientSuspension U)
    (Triangles.reverse U).hom (reverseSuspendedSpectrum_isIso U.obj)
  have hr : L.map (bd (inc f)) =
      L.map (collapse f) ≫ L.map (Triangles.reverse U) ≫ L.map (convenientSuspendedMap f) := by
    rw [← L.map_comp, ← L.map_comp]
    exact JointGeometry.StableModels.localized_maps_eq_of_homotopy (rotation f)
  have hi : inc w ≫ collapse (inc f) = bd (inc f) :=
    ObjectProperty.hom_ext _ (SpectrumMap.ext fun _ _ => rfl)
  refine ⟨_,_,w,collapseIso f ≪≫ L.mapIso r ≪≫ b,
    (L.mapIso (reflCone w)).symm ≪≫ collapseIso (inc f) ≪≫ c,?_⟩
  change L.map (inc w ≫ (reflCone w).hom) ≫ L.map (reflCone w).inv ≫
    L.map (collapse (inc f)) ≫ c.hom =
    (L.map (collapse f) ≫ L.map (Triangles.reverse U) ≫ b.hom) ≫ g
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (L.map (reflCone w).hom),
    ← L.map_comp, Iso.hom_inv_id, L.map_id, Category.id_comp,
    ← Category.assoc, ← L.map_comp, hi, hr, Category.assoc, Category.assoc, h,
    Category.assoc, Category.assoc]
end Rotation
theorem fiber {B C : Ho.{u}} (P : Presentation.{u}) (g : B ⟶ C) :
    ∃ (A : Ho.{u}) (f : A ⟶ B), Triangle P f g := by
  let e := P.comparison
  obtain ⟨U,V,w,b,c,h⟩ := asInclusion (e.inverse.map g)
  let y := e.functor.mapIso b ≪≫ e.counitIso.app B
  let z := e.functor.mapIso c ≪≫ e.counitIso.app C
  have eq : (seq P).map (convenientCofiberInclusion w) ≫ z.hom = y.hom ≫ g := by
    change e.functor.map (TriangleSpec.L.map (convenientCofiberInclusion w)) ≫
      e.functor.map c.hom ≫ e.counitIso.hom.app C =
      (e.functor.map b.hom ≫ e.counitIso.hom.app B) ≫ g
    rw [← Category.assoc, ← e.functor.map_comp, h, Functor.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg (fun t => e.functor.map b.hom ≫ t) (e.counitIso.hom.naturality g)
  refine ⟨(seq P).obj U, (seq P).map w ≫ y.hom, U,V,w,Iso.refl _,y.symm,z.symm,?_,?_⟩
  · change (_ ≫ y.hom) ≫ y.inv = 𝟙 _ ≫ _
    rw [Category.assoc, y.hom_inv_id, Category.comp_id, Category.id_comp]
  · change g ≫ z.inv = y.inv ≫ _
    apply (cancel_epi y.hom).mp
    erw [← Category.assoc, ← eq, Category.assoc, z.hom_inv_id, Category.comp_id,
      y.hom_inv_id_assoc]

theorem completion : TowerSpec.completion.{u} := by
  intro P E R F X D T
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  letI := p
  letI : Preadditive Ho.{u} := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
  obtain ⟨B,pr,hpr⟩ := products P T.obj
  obtain ⟨d,hd,h⟩ := comparison T B pr hpr
  obtain ⟨A,i,hi⟩ := fiber P d
  obtain ⟨x,hx⟩ := h A i hi
  exact ⟨{ prod := B, pr := pr, product := hpr, diff := d, formula := hd,
           target := A, into := i, limit := hi, compare := x, compatible := hx }⟩
open OrthogonalComparison ConvolutionSpec OrthogonalSpec LevelSpec LevelModel StableModel
variable {P : Presentation.{u}}

theorem triangleIso {A B C A' B' C' : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A' ⟶ B'} {g' : B' ⟶ C'} (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (l : f ≫ b.hom = a.hom ≫ f') (r : g ≫ c.hom = b.hom ≫ g')
    (h : Triangle P f' g') : Triangle P f g := by
  obtain ⟨U,V,w,x,y,z,l',r'⟩ := h
  refine ⟨U,V,w,a ≪≫ x,b ≪≫ y,c ≪≫ z,?_,?_⟩
  · simp only [Iso.trans_hom,← Category.assoc,l]
    rw [Category.assoc, l', Category.assoc]
  · simp only [Iso.trans_hom,← Category.assoc,r]
    rw [Category.assoc, r', Category.assoc]

section Models
variable (P : Presentation.{u})

private lemma nextModel {A : Sp.{u}} {Y : Ho.{u}} (f : orthQ.obj A ⟶ Y) :
    letI := P.model
    IsCofibrant A → ∃ (B : Sp.{u}) (i : A ⟶ B) (b : orthQ.obj B ≅ Y),
      Cofibration i ∧ orthQ.map i ≫ b.hom = f := by
  letI := P.model
  intro ha
  haveI : orthQ.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  obtain ⟨V,rfl⟩ := (Localization.Construction.objEquiv orthWeak).surjective Y
  change orthQ.obj A ⟶ orthQ.obj V at f
  obtain ⟨W,hw,j,_,hj⟩ := FibrantObject.HoCat.exists_resolution V
  have := Localization.inverts orthQ _ j ((weakEquivalence_iff _).mp hj)
  obtain ⟨m,hm⟩ := map_surjective_of_isLocalization orthQ A W (f ≫ orthQ.map j)
  let d := MorphismProperty.factorizationData (cofibrations Sp) (trivialFibrations Sp) m
  have := Localization.inverts orthQ (weakEquivalences Sp) d.p d.hp.2
  refine ⟨d.Z,d.i,asIso (orthQ.map d.p) ≪≫ (asIso (orthQ.map j)).symm,
    (cofibration_iff _).mpr d.hi,?_⟩
  change orthQ.map d.i ≫ orthQ.map d.p ≫ inv (orthQ.map j) = f
  rw [← Category.assoc, ← orthQ.map_comp, d.fac, hm, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

private lemma cofStage {A B : Sp.{u}} (i : A ⟶ B) :
    letI := P.model
    IsCofibrant A → Cofibration i →
      ∃ (D : Sp.{u}) (q : B ⟶ D), SmashSpec.cofiber i q := by
  letI := P.model
  letI := RealizationFiber.strictZeros.{u}
  exact RealizationFiber.coExists i

private lemma pasted {A B C : Sp.{u}} (i : A ⟶ B) (j : B ⟶ C) :
    letI := P.model
    IsCofibrant A → Cofibration i → Cofibration j →
    ∃ (U V W : Sp.{u}) (q : B ⟶ U) (r : C ⟶ V) (l : U ⟶ V) (d : V ⟶ W),
      Triangle P (orthQ.map i) (orthQ.map q) ∧
      Triangle P (orthQ.map (i ≫ j)) (orthQ.map r) ∧
      Triangle P (orthQ.map j) (orthQ.map (r ≫ d)) ∧
      Triangle P (orthQ.map l) (orthQ.map d) ∧ q ≫ l = j ≫ r := by
  letI := P.model
  intro ha hi hj
  obtain ⟨U,q,hq⟩ := cofStage P i ha hi
  have ht := RealizationFiber.coTriangle P hq
  obtain ⟨_,_,O,ho,a,b,s⟩ := hq
  let l := pushout.inr j q
  have hl : Cofibration l := by unfold l; infer_instance
  have hu : IsCofibrant U := (isCofibrant_iff_of_isInitial b ho).mpr
    ((cofibration_iff _).mpr ((cofibrations Sp).of_isPushout s.flip ((cofibration_iff _).mp hi)))
  obtain ⟨W,d,hd⟩ := cofStage P l hu hl
  have hd' := RealizationFiber.coTriangle P hd
  obtain ⟨_,_,T,hT,e,f,t⟩ := hd
  have sq := IsPushout.of_hasPushout j q
  refine ⟨U,_,W,q,pushout.inl j q,l,d,ht,?_,?_,hd',sq.w.symm⟩
  · exact RealizationFiber.coTriangle P ⟨ha,inferInstance,O,ho,_,_,s.paste_horiz sq⟩
  · exact RealizationFiber.coTriangle P ⟨isCofibrant_of_cofibration i,hj,T,hT,_,_,sq.paste_vert t⟩
end Models

theorem octahedron {A B C U V W : Ho.{u}} {i : A ⟶ B} {j : B ⟶ C}
    {q : B ⟶ U} {r : C ⟶ V} {t : C ⟶ W}
    (hq : Triangle P i q) (hr : Triangle P (i ≫ j) r) (ht : Triangle P j t) :
    ∃ (l : U ⟶ V) (d : V ⟶ W), q ≫ l = j ≫ r ∧ r ≫ d = t ∧ Triangle P l d := by
  letI := P.model
  obtain ⟨A',ha,⟨a⟩⟩ := cofRepresentative P A
  obtain ⟨B',i',b,hi,ei⟩ := nextModel P (a.hom ≫ i) ha
  obtain ⟨C',j',c,hj,ej⟩ := nextModel P (b.hom ≫ j) (isCofibrant_of_cofibration i' (hX := ha))
  obtain ⟨U',V',W',q',r',l',d',sq,sr,st,sl,h⟩ := pasted P i' j' ha hi hj
  have eij : orthQ.map (i' ≫ j') ≫ c.hom = a.hom ≫ i ≫ j := by
    rw [Functor.map_comp,Category.assoc,ej,← Category.assoc,ei,Category.assoc]
  obtain ⟨x,hx⟩ := matchTriangle sq hq a b ei
  obtain ⟨y,hy⟩ := matchTriangle sr hr a c eij
  obtain ⟨z,hz⟩ := matchTriangle st ht b c ej
  let l := x.inv ≫ orthQ.map l' ≫ y.hom
  let d := y.inv ≫ orthQ.map d' ≫ z.hom
  refine ⟨l,d,?_,?_,?_⟩
  · apply (cancel_epi b.hom).mp
    unfold l
    rw [← Category.assoc,← hx,Category.assoc,x.hom_inv_id_assoc,← Category.assoc,
      ← orthQ.map_comp,h,orthQ.map_comp,Category.assoc,hy,← Category.assoc,ej,Category.assoc]
  · apply (cancel_epi c.hom).mp
    unfold d
    rw [← Category.assoc,← hy,Category.assoc,y.hom_inv_id_assoc,← Category.assoc,
      ← orthQ.map_comp,hz]
  · exact triangleIso x.symm y.symm z.symm (by simp [l]) (by simp [d]) sl

theorem quotients : TowerSpec.quotients.{u} := by
  intro P E R F X D
  obtain ⟨Y,q,hq⟩ := cones D
  choose l d hl hd h using fun n =>
    octahedron (D.triangles n) (r := q (n+1)) (hq (n+1)) (hq n)
  exact ⟨{ obj := Y, q := q, cofiber := hq, down := d, comm := hd,
           incl := l, factor := hl, successive := h }⟩
section Smash
open OrthogonalComparison ConvolutionSpec OrthogonalSpec HomotopicalAlgebra MonoidalCategory
private lemma smashModel {A B C Y : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C}
    (h : letI := P.model; SmashSpec.cofiber i q)
    (hy : letI := P.model; IsCofibrant Y) :
    Triangle P (right P (orthQ.map i) (orthQ.obj Y)) (right P (orthQ.map q) (orthQ.obj Y)) := by
  letI := P.model
  letI := P.strict
  letI := P.sym
  letI := closedSmash P
  letI := P.derived
  letI := P.braiding
  letI := P.closedCof
  letI := P.descent
  have box : DerivedSmash.BoxLaw Sp.{u} := DerivedSmash.boxOfDay P.weak_eq P.cof_eq P.d P.maps
  have hh := DerivedSmash.mapCo _ (DerivedSmash.rightTensor box Y hy) h
  have ht := RealizationFiber.coTriangle P hh
  have ha := h.1
  have hi := h.2.1
  have hb := isCofibrant_of_cofibration i
  have hc := RealizationFiber.coCof h
  let F := CofibrantObject.ι ⋙ orthQ.{u}
  let e := Functor.Monoidal.commTensorRight F ⟨Y,hy⟩
  let a : CofibrantObject Sp := ⟨A,ha⟩
  let b : CofibrantObject Sp := ⟨B,hb⟩
  let c : CofibrantObject Sp := ⟨C,hc⟩
  exact triangleIso (e.app a) (e.app b) (e.app c)
    (e.hom.naturality (show a ⟶ b from ⟨i⟩))
    (e.hom.naturality (show b ⟶ c from ⟨q⟩)) ht

private lemma whiskerSquare {C : Type*} [Category* C] [MonoidalCategory C]
    {A B X A' B' X' : C} {f : A ⟶ B} {f' : A' ⟶ B'}
    {a : A ≅ A'} {b : B ≅ B'} (x : X ≅ X') (h : f ≫ b.hom = a.hom ≫ f') :
    f ▷ X ≫ (tensorIso b x).hom = (tensorIso a x).hom ≫ f' ▷ X' := by
  change f ▷ X ≫ (b.hom ⊗ₘ x.hom) = (a.hom ⊗ₘ x.hom) ≫ f' ▷ X'
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id,h]

theorem smashTriangle {A B C : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : Triangle P f g) (X : Ho.{u}) :
    Triangle P (right P f X) (right P g X) := by
  letI := P.model
  letI := P.derived
  obtain ⟨A',ha,⟨a⟩⟩ := cofRepresentative P A
  obtain ⟨B',i,b,hi,ei⟩ := nextModel P (a.hom ≫ f) ha
  obtain ⟨C',q,hq⟩ := cofStage P i ha hi
  obtain ⟨c,hc⟩ := matchTriangle (RealizationFiber.coTriangle P hq) h a b ei
  obtain ⟨Y,hy,⟨y⟩⟩ := cofRepresentative P X
  have t := smashModel (P := P) hq hy
  refine triangleIso (tensorIso a y).symm (tensorIso b y).symm (tensorIso c y).symm ?_ ?_ t
  · exact ((tensorIso a y).inv_comp_eq.mpr (by
      erw [← Category.assoc, ← whiskerSquare y ei, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl)).symm
  · exact ((tensorIso b y).inv_comp_eq.mpr (by
      erw [← Category.assoc, ← whiskerSquare y hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl)).symm

private lemma localTensor {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {A B : C} (l : A ⟶ B) (I Y : C) (h : IsIso (l ▷ Y)) : IsIso (l ▷ (I ⊗ Y)) := by
  have k : IsIso (l ▷ (Y ⊗ I)) := by
    have e : l ▷ (Y ⊗ I) = (α_ A Y I).inv ≫ l ▷ Y ▷ I ≫ (α_ B Y I).hom := by
      rw [associator_naturality_left, Iso.inv_hom_id_assoc]
    rw [e]
    infer_instance
  have e : l ▷ (I ⊗ Y) = A ◁ (β_ Y I).inv ≫ l ▷ (Y ⊗ I) ≫ B ◁ (β_ Y I).hom := by
    rw [← whisker_exchange, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  rw [e]
  infer_instance

variable {E : Ho.{u}} {R : StableRing P E} (F : Fiber P R) (X : Ho.{u})

theorem localStages (hx : IsIso (right P F.loc X)) :
    ∀ n, IsIso (right P F.loc (stage F X n)) := by
  letI := P.derived
  letI := P.braiding
  intro n
  induction n with
  | zero => exact hx
  | succ n ih => exact localTensor F.loc F.I (stage F X n) ih

theorem resolution (hx : IsIso (right P F.loc X)) : Nonempty (Resolution F X) := by
  letI := P.derived
  refine ⟨⟨localStages F X hx, fun n => ?_⟩⟩
  let Y := stage F X n
  have h : IsIso (F.loc ▷ Y) := localStages F X hx n
  let b := (λ_ Y).symm ≪≫ @asIso _ _ _ _ (F.loc ▷ Y) h
  refine triangleIso (Iso.refl _) b (Iso.refl _) ?_ ?_ (smashTriangle F.fiber Y)
  · change (F.i ▷ Y ≫ inv (F.loc ▷ Y) ≫ (λ_ Y).hom) ≫
      (λ_ Y).inv ≫ F.loc ▷ Y = 𝟙 _ ≫ F.i ▷ Y
    erw [Category.assoc, Category.assoc (inv (F.loc ▷ Y)), Iso.hom_inv_id_assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  · change ((λ_ Y).inv ≫ unit P R ▷ Y) ≫ 𝟙 _ =
      ((λ_ Y).inv ≫ F.loc ▷ Y) ≫ F.η ▷ Y
    erw [Category.comp_id,Category.assoc,← comp_whiskerRight,F.extendsUnit]

theorem geometry : TowerSpec.geometry.{u} := by
  intro P E R F X hx
  obtain ⟨D⟩ := resolution F X hx
  obtain ⟨T⟩ := quotients D
  exact ⟨D,T,completion T⟩
end Smash

theorem unitResolution : TowerSpec.unitResolution.{u} := by
  intro P E R X
  letI := P.derived
  have loc (Y : Ho.{u}) : IsIso (right P (𝟙 (sphere P)) Y) := by
    unfold right
    rw [id_whiskerRight]
    exact IsIso.id _
  obtain ⟨I,i,hi⟩ := fiber P (unit P R)
  let F : Fiber P R := {
    U := sphere P, loc := 𝟙 _, idempotent := loc _, localE := loc _,
    η := unit P R, extendsUnit := Category.id_comp _, I := I, i := i, fiber := hi }
  obtain ⟨D,T,L⟩ := geometry F X (loc X)
  exact ⟨F,IsIso.id _,D,T,L,construction D⟩

section InputFiltration
open MonoidalCategory
private lemma moveUniversal {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) (G : C ⥤ Ab.{u}) (H : D ⥤ Ab.{u}) (t : G ≅ e.functor ⋙ H)
    (A : C) (h : Triangles.represents G A) :
    Triangles.represents H (e.functor.obj A) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨t.hom.app A x, fun B => ?_⟩
  let b := e.counitIso.app B
  let k := e.fullyFaithfulFunctor.homEquiv (X := A) (Y := e.inverse.obj B)
  have eq : (fun f : e.functor.obj A ⟶ B => H.map f (t.hom.app A x)) ∘
      (fun f : A ⟶ e.inverse.obj B => e.functor.map f ≫ b.hom) =
      (H.map b.hom) ∘ (t.hom.app (e.inverse.obj B)) ∘
        (fun f : A ⟶ e.inverse.obj B => G.map f x) := by
    funext f
    simp only [Function.comp_apply,H.map_comp, ConcreteCategory.comp_apply]
    exact congrArg (H.map b.hom) (ConcreteCategory.congr_hom (t.hom.naturality f).symm x)
  have hb : Function.Bijective (fun f : A ⟶ e.inverse.obj B => e.functor.map f ≫ b.hom) := by
    convert ((Iso.refl _).homCongr b).bijective.comp k.bijective using 1
    funext f
    exact (Category.id_comp _).symm
  rw [← hb.of_comp_iff,eq]
  exact ((ConcreteCategory.isIso_iff_bijective _).mp (H.mapIso b).isIso_hom).comp
    (((ConcreteCategory.isIso_iff_bijective _).mp (t.app _).isIso_hom).comp (hx _))

theorem sphereTests : TowerSpec.sphereTests.{u} := by
  intro P j
  haveI : localizeSpectrum.{u}.IsLocalization stableEquivalences :=
    inferInstanceAs (stableEquivalences.Q.IsLocalization stableEquivalences)
  let H := P.comparison.functor ⋙ homotopy j
  let t : Triangles.P j ≅ H := Localization.liftNatIso localizeSpectrum stableEquivalences
    (localizeSpectrum ⋙ Triangles.P j) (localizeSpectrum ⋙ H) _ _
    (Triangles.πfac j ≪≫ (onSequential P j).symm ≪≫ Functor.associator _ _ _)
  exact ⟨Triangles.sphereSeq,rfl, moveUniversal P.comparison (Triangles.P j)
    (homotopy j) t _ (Triangles.repAll j)⟩

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X} {T : Quotients D}

lemma pullbackFiltration (L : Completion T) (j : ℤ) (s : ℕ) (x : group X j) :
    (homotopy j).map L.compare x ∈ filtration L j s ↔
    ∃ y : group (stage F X s) j, (homotopy j).map (toInput D s) y = x := by
  change (homotopy j).map (L.into ≫ L.pr s) ((homotopy j).map L.compare x) = 0 ↔ _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, L.compatible]
  exact Adams.triangleExact (T.cofiber s) j x

lemma filteredRepresentative (L : Completion T) {A : Ho.{u}} {j : ℤ} {a : group A j}
    (ha : Universal A j a) (s : ℕ) (f : A ⟶ X)
    (hf : (homotopy j).map (f ≫ L.compare) a ∈ filtration L j s) :
    ∃ b : A ⟶ stage F X s, b ≫ toInput D s = f := by
  rw [Functor.map_comp,ConcreteCategory.comp_apply,pullbackFiltration] at hf
  obtain ⟨y,hy⟩ := hf
  obtain ⟨b,hb⟩ := (ha _).2 y
  refine ⟨b,(ha X).1 ?_⟩
  change (homotopy j).map (b ≫ toInput D s) a = _
  change (homotopy j).map b a = y at hb
  rw [Functor.map_comp, ConcreteCategory.comp_apply, hb, hy]

theorem filtered : TowerSpec.filtered.{u} := by
  intro P E R F X Y Z D G H U V W L N O
  letI := P.derived
  intro A B m s t i j a b ha hb f g hf hg w
  obtain ⟨x,rfl⟩ := filteredRepresentative L ha s f hf
  obtain ⟨y,rfl⟩ := filteredRepresentative N hb t g hg
  obtain ⟨k,hk⟩ := stageProduct D G H m s t
  rw [← tensorHom_comp_tensorHom, Category.assoc, ← Category.assoc _ m, ← hk,
    ← Category.assoc, ← Category.assoc, Functor.map_comp _ _ O.compare,
    ConcreteCategory.comp_apply,pullbackFiltration]
  exact ⟨(homotopy (i+j)).map ((x ⊗ₘ y) ≫ k) w, by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]⟩
end InputFiltration
namespace Pairing
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  (E : C) [MonObj E]
def inE (X : C) : X ⟶ E ⊗ X := (λ_ X).inv ≫ MonObj.one ▷ X
def mulE {X Y Z : C} (f : X ⊗ Y ⟶ Z) : (E ⊗ X) ⊗ (E ⊗ Y) ⟶ E ⊗ Z :=
  tensorμ E X E Y ≫ (MonObj.mul ⊗ₘ f)

lemma lift {X Y Z : C} (f : X ⊗ Y ⟶ Z) :
    (inE E X ⊗ₘ inE E Y) ≫ mulE E f = f ≫ inE E Z := by
  unfold inE mulE
  apply (cancel_epi ((λ_ X).hom ⊗ₘ (λ_ Y).hom)).mp
  rw [← Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, ← tensorHom_id, ← tensorHom_id (MonObj.one (X := E)) Y,
    tensorμ_natural_assoc, tensorHom_comp_tensorHom, MonObj.one_mul_hom,
    id_tensorHom, whiskerLeft_id, Category.id_comp, leftUnitor_monoidal]
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc]
  rw [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc,
    ← whisker_exchange]
end Pairing

theorem leadingPairing : TowerSpec.leadingPairing.{u} := by
  intro P E R F X Y Z D G H
  letI := P.derived
  letI := P.braiding
  letI : MonObj E := R
  intro m s t
  obtain ⟨w,hw⟩ := stageProduct D G H m s t
  exact ⟨w,hw,Pairing.lift E (X := stage F X s) (Y := stage F Y t) w⟩


namespace PairDescent
open Products
variable {C D T : Couple.{u}} {S : Sequence C} {U : Sequence D} {V : Sequence T}
  {M : Layers C D T} {t : ℕ}

lemma rule (L : Lifts M) (P : Product S U V M t) : Leibniz P := by
  intro p q n m a b i₁ i₂ c ha hb hi hj hc g h
  obtain ⟨x,hx,rfl⟩ := (S.page t p n).onto g
  obtain ⟨y,hy,rfl⟩ := (U.page t q m).onto h
  obtain ⟨w,v,z,hw,hv,hz,e⟩ := L t p q n m a b i₁ i₂ c ha hb hi hj hc x y hx hy
  obtain ⟨hu,eu⟩ := P.reps p q n m a b ha hb x y hx hy
  rw [eu, V.formula _ _ _ _ _ _ _ _ (Bj z) ⟨z,hz,rfl⟩,
    S.formula _ _ _ _ _ _ _ _ (Bj w) ⟨w,hw,rfl⟩,
    U.formula _ _ _ _ _ _ _ _ (Bj v) ⟨v,hv,rfl⟩]
  obtain ⟨hl,el⟩ := P.reps i₁ q (n+1) m c (b+1) (by omega) (by omega) _ y (Bj w) hy
  obtain ⟨hr,er⟩ := P.reps p i₂ n (m+1) c (b+1) (by omega) (by omega) x _ hx (Bj v)
  rw [el,er]
  by_cases hn : Even n
  · simp [Products.sign, hn] at e ⊢
    obtain ⟨_,u⟩ := (V.page t c (b+1)).plus _ _ hl hr
    rw [← u, Page.eq,e,sub_self]
    exact Bzero
  · simp [Products.sign, hn, ← sub_eq_add_neg] at e ⊢
    rw [← Page.minus,Page.eq,e,sub_self]
    exact Bzero

def Respects (M : Layers C D T) (t : ℕ) : Prop :=
  ∀ p q n m a b ha hb x y,
    (B C t p n x ∧ Z D t q m y ∨ Z C t p n x ∧ B D t q m y) →
      B T t a b (M p q n m a b ha hb x y)

lemma advance (P : Product S U V M t) (H : Leibniz P) : Respects M (t+1) := by
  intro p q n m a b ha hb x y h
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · obtain ⟨p,rfl⟩ : ∃ i : ℤ, p = i+1+t := ⟨p-1-t,by omega⟩
    obtain ⟨n,rfl⟩ : ∃ i : ℤ, n = i+1 := ⟨n-1,by omega⟩
    have zx := (nested _ _ _ _ _).1 ((nested _ _ _ _ _).2.2 hx)
    have zy := (nested _ _ _ _ _).1 hy
    obtain ⟨g,eg⟩ := (S.boundaries t p _ n rfl x zx).mpr hx
    have ey := (U.cycles t q _ m rfl y zy).mpr hy
    obtain rfl : b = n+m+1 := by omega
    obtain ⟨z,e⟩ := P.reps _ _ _ _ a _ ha hb x y zx zy
    apply (V.boundaries t (p+q) a (n+m) (by omega) _ z).mp
    refine ⟨P.mul p q n m _ _ rfl rfl g ((U.page t q m).cls y zy),?_⟩
    rw [H _ _ _ _ _ _ _ (q+1+t) _ _ _ rfl rfl,eg,ey,map_zero,e]
    simp [Products.sign]
  · obtain ⟨q,rfl⟩ : ∃ i : ℤ, q = i+1+t := ⟨q-1-t,by omega⟩
    obtain ⟨m,rfl⟩ : ∃ i : ℤ, m = i+1 := ⟨m-1,by omega⟩
    have zx := (nested _ _ _ _ _).1 hx
    have zy := (nested _ _ _ _ _).1 ((nested _ _ _ _ _).2.2 hy)
    obtain ⟨g,eg⟩ := (U.boundaries t q _ m rfl y zy).mpr hy
    have ex := (S.cycles t p _ n rfl x zx).mpr hx
    obtain rfl : b = n+m+1 := by omega
    obtain ⟨z,e⟩ := P.reps _ _ _ _ a _ ha hb x y zx zy
    apply (V.boundaries t (p+q) a (n+m) (by omega) _ z).mp
    refine ⟨Products.sign n (P.mul p q n m _ _ rfl rfl ((S.page t p n).cls x zx) g),?_⟩
    have l := H p q n m _ _ _ _ a rfl rfl rfl rfl (by omega) ((S.page t p n).cls x zx) g
    rw [ex,eg,e,map_zero,AddMonoidHom.zero_apply,zero_add] at l
    by_cases hn : Even n <;> simp [Products.sign,hn] at l ⊢ <;> simp [l]

lemma induced (S : Sequence C) (U : Sequence D) (V : Sequence T)
    (L : Lifts M) (H : Respects M t) : Nonempty (Product S U V M t) := by
  have build (p q n m a b : ℤ) (ha : a = p+q) (hb : b = n+m) :
      ∃ f : (S.page t p n).G →+ (U.page t q m).G →+ (V.page t a b).G,
        ∀ x y hx hy, ∃ h, f ((S.page t p n).cls x hx) ((U.page t q m).cls y hy) =
          (V.page t a b).cls (M p q n m a b ha hb x y) h := by
    let μ := M p q n m a b ha hb
    have cyc {x y} (hx : Z C t p n x) (hy : Z D t q m y) : Z T t a b (μ x y) := by
      obtain ⟨_,_,z,_,_,hz,_⟩ := L t p q n m a b _ _ _ ha hb rfl rfl rfl x y hx hy
      exact ⟨z,hz⟩
    choose r hr er using (S.page t p n).onto
    choose s hs es using (U.page t q m).onto
    let f := fun g h => (V.page t a b).cls _ (cyc (hr g) (hs h))
    have reps (x y) (hx : Z C t p n x) (hy : Z D t q m y) :
        f ((S.page t p n).cls x hx) ((U.page t q m).cls y hy) =
          (V.page t a b).cls _ (cyc hx hy) := by
      let g := (S.page t p n).cls x hx
      let h := (U.page t q m).cls y hy
      apply Eq.trans (b := (V.page t a b).cls _ (cyc hx (hs h)))
      · apply (V.page t a b).eq _ _ _ _ |>.mpr
        rw [← AddMonoidHom.sub_apply, ← map_sub]
        exact H _ _ _ _ _ _ _ _ _ _ (.inl ⟨(Page.eq _ _ _ _ _).mp (er g),hs h⟩)
      · apply (V.page t a b).eq _ _ _ _ |>.mpr
        rw [← map_sub]
        exact H _ _ _ _ _ _ _ _ _ _ (.inr ⟨hx,(Page.eq _ _ _ _ _).mp (es h)⟩)
    have right (g h k) : f g (h+k) = f g h + f g k := by
      obtain ⟨x,hx,rfl⟩ := (S.page t p n).onto g
      obtain ⟨y,hy,rfl⟩ := (U.page t q m).onto h
      obtain ⟨z,hz,rfl⟩ := (U.page t q m).onto k
      obtain ⟨_,e⟩ := (U.page t q m).plus _ _ hy hz
      obtain ⟨_,l⟩ := (V.page t a b).plus _ _ (cyc hx hy) (cyc hx hz)
      rw [← e,reps,reps,reps,← l,Page.eq,map_add,sub_self]
      exact Bzero
    refine ⟨AddMonoidHom.mk' (fun g => AddMonoidHom.mk' (f g) (right g)) ?_,
      fun x y hx hy => ⟨_,reps x y hx hy⟩⟩
    intro g h
    ext k
    change f (g+h) k = f g k + f h k
    obtain ⟨x,hx,rfl⟩ := (S.page t p n).onto g
    obtain ⟨y,hy,rfl⟩ := (S.page t p n).onto h
    obtain ⟨z,hz,rfl⟩ := (U.page t q m).onto k
    obtain ⟨_,e⟩ := (S.page t p n).plus _ _ hx hy
    obtain ⟨_,l⟩ := (V.page t a b).plus _ _ (cyc hx hz) (cyc hy hz)
    rw [← e,reps,reps,reps,← l,Page.eq,map_add,AddMonoidHom.add_apply,sub_self]
    exact Bzero
  choose f hf using build
  exact ⟨⟨f,hf⟩⟩
end PairDescent

open PairDescent in
theorem productDescent : TowerSpec.productDescent.{u} := by
  intro C D T S U V M L t
  induction t with
  | zero =>
    have h : Respects M 0 := by
      intro p q n m a b ha hb x y H
      rw [(V.initial _ _ _).2]
      rcases H with ⟨hx,_⟩ | ⟨_,hy⟩
      · rw [(S.initial _ _ _).2.mp hx,map_zero,AddMonoidHom.zero_apply]
      · rw [(U.initial _ _ _).2.mp hy,map_zero]
    obtain ⟨P⟩ := induced S U V L h
    exact ⟨P,rule L P⟩
  | succ t ih =>
    obtain ⟨P,h⟩ := ih
    obtain ⟨Q⟩ := induced S U V L (advance P h)
    exact ⟨Q,rule L Q⟩
namespace Symbols
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X} {M : Models D} (h : Laws M)
def f (p n : ℤ) : (couple M h).D p n →+ group X (-n) :=
  ((homotopy (-n)).map (toInput D p.toNat)).hom
lemma compat (p n : ℤ) (x : (couple M h).D (p+1) n) :
    f h p n (i (couple M h) p n x) = f h (p+1) n x := by
  change (homotopy (-n)).map (toInput D p.toNat) (lower D p n x) =
    (homotopy (-n)).map (toInput D (p+1).toNat) x
  cases p with
  | ofNat s =>
    change _ = (homotopy (-n)).map (step F X s (D.localStage s) ≫ toInput D s) x
    rw [Functor.map_comp]
    rfl
  | negSucc s => cases s <;> rfl

lemma down {a b n : ℤ} {x : (couple M h).D b n} {y : (couple M h).D a n}
    (g : Down (couple M h) n a b x y) : f h a n y = f h b n x := by
  induction g with
  | refl => rfl
  | step g ih => rw [compat,ih]

lemma inj (a n : ℤ) (ha : a ≤ 0) : Function.Injective (f h a n) := by
  change Function.Injective ((homotopy (-n)).map (toInput D a.toNat)).hom
  erw [show a.toNat = 0 by omega, show toInput D 0 = 𝟙 X from rfl, CategoryTheory.Functor.map_id]
  exact Function.injective_id

lemma stable {p n : ℤ} {t : ℕ} (ht : p ≤ t) (y : (couple M h).D p n) :
    B (couple M h) t p n (j (couple M h) p n y) ↔
      f h p n y ∈ (f h (p+1) n).range := by
  constructor
  · rintro ⟨z,g,e⟩
    obtain ⟨w,hw⟩ := (ij (C := couple M h) (y-z)).mp (by rw [map_sub,e,sub_self])
    refine ⟨w,?_⟩
    rw [← compat,hw,map_sub,← down h g,map_zero,sub_zero]
  · rintro ⟨w,e⟩
    obtain ⟨z,g⟩ := Down.total (by omega : p-↑t ≤ p) (y-i (couple M h) p n w)
    have ez : z = 0 := inj h _ n (by omega) (by rw [down h g,map_sub,compat,e,sub_self,map_zero])
    subst z
    exact ⟨_,g,by rw [map_sub,(ij _).mpr ⟨w,rfl⟩,sub_zero]⟩

lemma symbolMap (S : Sequence (couple M h)) {p n : ℤ} {t : ℕ} (ht : p ≤ t) :
    ∃ σ : (f h p n).range →+ (S.page t p n).G,
      (∀ x, σ x = 0 ↔ x.val ∈ (f h (p+1) n).range) ∧
      ∀ y, ∃ hy, σ ⟨_,y,rfl⟩ = (S.page t p n).cls (j (couple M h) p n y) hy := by
  let Q := S.page t p n
  let Rel := fun (a : (f h p n).range) (b : Q.G) => ∃ y, f h p n y = a.val ∧
    Q.cls (j (couple M h) p n y) (Bj _) = b
  have tot (a) : ∃ b, Rel a b := by
    obtain ⟨y,e⟩ := a.property
    exact ⟨_,y,e,rfl⟩
  have sub : ∀ a b z w, Rel a z → Rel b w → Rel (a-b) (z-w) := by
    rintro a b _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨x-y,by rw [map_sub,hx,hy]; rfl,?_⟩
    rw [← Q.minus,Q.eq,map_sub,sub_self]
    exact Bzero
  have ker : ∀ z, Rel 0 z → z = 0 := by
    rintro _ ⟨y,e,rfl⟩
    rw [Q.zero,stable h ht,e]
    exact (f h (p+1) n).range.zero_mem
  obtain ⟨σ,e⟩ := descend Rel tot sub ker
  have formula (y) : σ ⟨_,y,rfl⟩ = Q.cls (j (couple M h) p n y) (Bj _) :=
    e _ _ ⟨y,rfl,rfl⟩
  refine ⟨σ,?_,fun y => ⟨_,formula y⟩⟩
  rintro ⟨_,y,rfl⟩
  rw [formula,Q.zero,stable h ht]
end Symbols

theorem symbols : TowerSpec.symbols.{u} := by
  intro P E R F X D M h S s t n ht
  exact Symbols.symbolMap h S (p := s) (n := n) (t := t) (by omega)


open MonoidalCategory in
theorem productSymbols : TowerSpec.productSymbols.{u} := by
  intro P E R F X Y W D G H M h V
  letI := P.derived
  intro m s t
  obtain ⟨w,hw,he⟩ := leadingPairing D G H m s t
  refine ⟨w,hw,?_⟩
  intro A B x y n a r
  dsimp only
  erw [← tensorHom_comp_tensorHom, Category.assoc, he, ← tensorHom_comp_tensorHom,
    Category.assoc, ← hw, ← Category.assoc (x ⊗ₘ y) w, ← Category.assoc (x ⊗ₘ y) w (toInput H _)]
  let d : (couple M h).D (s+t : ℕ) n := (homotopy (-n)).map ((x ⊗ₘ y) ≫ w) a
  erw [Functor.map_comp _ _ (AdamsSpec.insert _ _ _), Functor.map_comp _ ((x ⊗ₘ y) ≫ w) (toInput H (s+t))]
  refine ⟨Bj (C := couple M h) (p := (s+t : ℕ)) (n := n) d,?_⟩
  intro hr b
  refine ⟨Bj _,?_⟩
  change (V.page r (s+t : ℕ) n).cls (j (couple M h) (s+t : ℕ) n d) (Bj d) = _ ↔
    Symbols.f h (s+t : ℕ) n d - Symbols.f h (s+t : ℕ) n b ∈
      (Symbols.f h ((s+t : ℕ)+1) n).range
  erw [Page.eq,← map_sub,Symbols.stable h (by omega),map_sub]


namespace SmashEvaluation
open MonoidalCategory
open Limits
variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

lemma addExact (H : C ⥤ Ab.{u})
    (h : ∀ {A B : C} (f : A ⟶ B), ∃ (D : C) (g : B ⟶ D),
        f ≫ g = 0 ∧ Function.Exact (H.map f) (H.map g))
    {A B : C} (a b : A ⟶ B) (x : H.obj A) :
    H.map (a+b) x = H.map a x + H.map b x := by
  obtain ⟨D,g,hg,he⟩ := h (biprod.inl : A ⟶ A ⊞ A)
  have hz (Y Z : C) (w : H.obj Y) : H.map (0 : Y ⟶ Z) w = 0 := by
    have e : (0 : Y ⟶ Z) = (0 : Y ⟶ A) ≫ biprod.inl ≫ g ≫ (0 : D ⟶ Z) := by simp
    rw [e,H.map_comp,H.map_comp,H.map_comp,ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,
      (he _).mpr ⟨_,rfl⟩,map_zero]
  let d := biprod.lift (𝟙 A) (𝟙 A)
  have eg : g = biprod.snd ≫ biprod.inr ≫ g := by
    apply biprod.hom_ext'
    · rw [hg,biprod.inl_snd_assoc,zero_comp]
    · rw [biprod.inr_snd_assoc]
  have ed : d ≫ g = biprod.inr ≫ g := by
    calc
      _ = d ≫ biprod.snd ≫ biprod.inr ≫ g := congrArg (d ≫ ·) eg
      _ = _ := by rw [← Category.assoc, biprod.lift_snd, Category.id_comp]
  obtain ⟨y,hy⟩ := (he (H.map d x - H.map biprod.inr x)).mp (by
    rw [map_sub,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← H.map_comp,← H.map_comp,ed,sub_self])
  change H.map biprod.inl y = _ at hy
  have ey := congrArg (fun z => H.map biprod.fst z) hy
  dsimp only at ey
  rw [map_sub,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply,← H.map_comp,← H.map_comp,← H.map_comp,
    biprod.inl_fst,biprod.inr_fst,biprod.lift_fst,hz,sub_zero,H.map_id] at ey
  change y = x at ey
  subst y
  have hab : d ≫ biprod.desc a b = a+b := by
    rw [biprod.lift_desc,Category.id_comp,Category.id_comp]
  rw [← hab,H.map_comp,ConcreteCategory.comp_apply,sub_eq_iff_eq_add.mp hy.symm,map_add,
    ← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    ← H.map_comp,← H.map_comp,biprod.inl_desc,biprod.inr_desc]

variable [MonoidalCategory C]

lemma addTensor (H : C ⥤ Ab.{u})
    (h : ∀ (W : C) {A B : C} (f : A ⟶ B), ∃ (D : C) (g : B ⟶ D),
      f ≫ g = 0 ∧ Function.Exact (H.map (f ▷ W)) (H.map (g ▷ W)))
    {A B X Y : C} (z : H.obj (A ⊗ B)) (f f' : A ⟶ X) (g : B ⟶ Y) :
    H.map ((f+f') ⊗ₘ g) z = H.map (f ⊗ₘ g) z + H.map (f' ⊗ₘ g) z := by
  have e : H.map ((f+f') ▷ B) z = H.map (f ▷ B) z + H.map (f' ▷ B) z :=
    addExact (tensorRight B ⋙ H) (h B) f f' z
  simp only [MonoidalCategory.tensorHom_def,H.map_comp,ConcreteCategory.comp_apply,e,map_add]

variable [BraidedCategory C]
lemma addTensor' (H : C ⥤ Ab.{u})
    (h : ∀ (W : C) {A B : C} (f : A ⟶ B), ∃ (D : C) (g : B ⟶ D),
      f ≫ g = 0 ∧ Function.Exact (H.map (f ▷ W)) (H.map (g ▷ W)))
    {A B X Y : C} (z : H.obj (A ⊗ B)) (f : A ⟶ X) (g g' : B ⟶ Y) :
    H.map (f ⊗ₘ (g+g')) z = H.map (f ⊗ₘ g) z + H.map (f ⊗ₘ g') z := by
  have e (k : B ⟶ Y) : f ⊗ₘ k = (β_ A B).hom ≫ (k ⊗ₘ f) ≫ (β_ X Y).inv := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality,Category.assoc,
      Iso.hom_inv_id,Category.comp_id]
  rw [e (g+g'), e g,e g']
  simp only [H.map_comp,ConcreteCategory.comp_apply,addTensor H h,map_add]

lemma bilinear (H L N : C ⥤ Ab.{u})
    (h : ∀ (W : C) {A B : C} (f : A ⟶ B), ∃ (D : C) (g : B ⟶ D),
      f ≫ g = 0 ∧ Function.Exact (H.map (f ▷ W)) (H.map (g ▷ W)))
    {A B X Y W : C} (m : X ⊗ Y ⟶ W) (z : H.obj (A ⊗ B))
    (l : (A ⟶ X) ≃+ L.obj X) (r : (B ⟶ Y) ≃+ N.obj Y) :
    ∃ μ : L.obj X →+ N.obj Y →+ H.obj W, ∀ f g, μ (l f) (r g) =
      H.map ((f ⊗ₘ g) ≫ m) z := by
  let F := fun (a : L.obj X) (b : N.obj Y) => H.map ((l.symm a ⊗ₘ r.symm b) ≫ m) z
  have right (a b c) : F a (b+c) = F a b + F a c := by
    simp only [F,map_add,H.map_comp,ConcreteCategory.comp_apply,addTensor' H h]
  refine ⟨AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (F a) (right a)) ?_,?_⟩
  · intro a b
    ext c
    change F (a+b) c = F a c + F b c
    simp only [F,map_add,H.map_comp,ConcreteCategory.comp_apply,addTensor H h]
  · intro f g
    change F (l f) (r g) = _
    simp only [F,AddEquiv.symm_apply_apply]
end SmashEvaluation

open Limits in
lemma triangleZero [Preadditive Ho.{u}] {P : Presentation.{u}} {A B C : Ho.{u}}
    {f : A ⟶ B} {g : B ⟶ C} (h : Triangle P f g) : f ≫ g = 0 := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  letI := p
  obtain ⟨U,V,w,a,b,c,l,r⟩ := h
  have e : TriangleSpec.L.map w ≫ TriangleSpec.L.map (convenientCofiberInclusion w) = 0 :=
    (((Triangles.exactness p w).1 _).2 _).mpr ⟨𝟙 _, Category.id_comp _⟩
  apply (cancel_mono c.hom).mp
  rw [Category.assoc,r,← Category.assoc,l,Category.assoc,zero_comp]
  change a.hom ≫ P.comparison.functor.map (TriangleSpec.L.map w) ≫
    P.comparison.functor.map (TriangleSpec.L.map (convenientCofiberInclusion w)) = _
  rw [← Functor.map_comp,e,fullZero,comp_zero]

open Limits MonoidalCategory in
theorem smashPairings : TowerSpec.smashPairings.{u} := by
  intro P
  letI := P.derived
  letI := P.braiding
  intro A B X Y W i j k a b ha hb m z
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  letI := p
  letI : Preadditive Ho.{u} := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
  letI : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  letI : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  letI : HasBinaryProducts Ho.{u} := Adjunction.hasLimitsOfShape_of_equivalence P.comparison.inverse
  letI : HasBinaryBiproducts Ho.{u} := HasBinaryBiproducts.of_hasBinaryProducts
  let l : (A ⟶ X) ≃+ group X i :=
    { toEquiv := Equiv.ofBijective _ (ha X)
      map_add' := Triangles.addEval (homotopy i) A a ha X }
  let r : (B ⟶ Y) ≃+ group Y j :=
    { toEquiv := Equiv.ofBijective _ (hb Y)
      map_add' := Triangles.addEval (homotopy j) B b hb Y }
  refine SmashEvaluation.bilinear (homotopy k) (homotopy i) (homotopy j) ?_ m z l r
  intro T U V f
  obtain ⟨D,g,h⟩ := cofiber P f
  exact ⟨D,g,triangleZero h,Adams.triangleExact (smashTriangle h T) k⟩
namespace GradedProof
open TowerSpec.Graded
variable {X Y W : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup W]

lemma descendPair (A A' : AddSubgroup X) (B B' : AddSubgroup Y) (D D' : AddSubgroup W)
    (m : X →+ Y →+ W)
    (h : ∀ x : A, ∀ y : B, m x y ∈ D)
    (hl : ∀ x : A, x.val ∈ A' → ∀ y : B, m x y ∈ D')
    (hr : ∀ x : A, ∀ y : B, y.val ∈ B' → m x y ∈ D') :
    ∃ μ : Piece A A' →+ Piece B B' →+ Piece D D', ∀ x : A, ∀ y : B,
      μ (symbol A A' x) (symbol B B' y) = symbol D D' ⟨_,h x y⟩ := by
  let v (x : A) : B →+ D := AddMonoidHom.mk' (fun y => ⟨_,h x y⟩)
    (fun a b => Subtype.ext (map_add (m x) a.val b.val))
  have vr (x : A) : B'.comap B.subtype ≤ ((symbol D D').comp (v x)).ker := by
    intro y hy
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hr x y hy)
  let w (x : A) := QuotientAddGroup.lift _ _ (vr x)
  have wl (x x' : A) : w (x+x') = w x + w x' := by
    apply AddMonoidHom.ext
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      change symbol D D' (v (x+x') y) = symbol D D' (v x y) + symbol D D' (v x' y)
      rw [← map_add]
      apply congrArg
      apply Subtype.ext
      change m (x.val+x'.val) y = m x.val y + m x'.val y
      rw [map_add,AddMonoidHom.add_apply]
  let r := AddMonoidHom.mk' w wl
  have ker : A'.comap A.subtype ≤ r.ker := by
    intro x hx
    apply AddMonoidHom.mem_ker.mpr
    apply AddMonoidHom.ext
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      change symbol D D' (v x y) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr (hl x hx y)
  exact ⟨QuotientAddGroup.lift _ r ker,fun _ _ => rfl⟩
end GradedProof

open TowerSpec.Graded MonoidalCategory in
theorem gradedPairings : TowerSpec.gradedPairings.{u} := by
  intro P E R F X Y W D G H
  letI := P.derived
  intro A B i j k a b ha hb m z
  obtain ⟨μ,e⟩ := smashPairings P ha hb m z
  have closed (s t : ℕ) (x : group X i) (y : group Y j)
      (hx : x ∈ image D i s) (hy : y ∈ image G j t) : μ x y ∈ image H k (s+t) := by
    obtain ⟨x',rfl⟩ := hx
    obtain ⟨y',rfl⟩ := hy
    obtain ⟨f,rfl⟩ := (ha (stage F X s)).2 x'
    obtain ⟨g,rfl⟩ := (hb (stage F Y t)).2 y'
    obtain ⟨w,hw⟩ := stageProduct D G H m s t
    refine ⟨(homotopy k).map ((f ⊗ₘ g) ≫ w) z,?_⟩
    change (homotopy k).map (toInput H (s+t)) ((homotopy k).map ((f ⊗ₘ g) ≫ w) z) =
      μ ((homotopy i).map (toInput D s) ((homotopy i).map f a))
        ((homotopy j).map (toInput G t) ((homotopy j).map g b))
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply,← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,
      e,← tensorHom_comp_tensorHom,Category.assoc,hw,Category.assoc]
  refine ⟨μ,e,?_⟩
  intro s t
  obtain ⟨ν,hν⟩ := GradedProof.descendPair (image D i s) (image D i (s+1))
    (image G j t) (image G j (t+1)) (image H k (s+t)) (image H k (s+t+1)) μ
    (fun x y => closed s t x y x.property y.property)
    (fun x hx y => by simpa only [Nat.succ_add] using closed (s+1) t x y hx y.property)
    (fun x y hy => closed s (t+1) x y x.property hy)
  exact ⟨ν,fun x y => ⟨_,hν x y⟩⟩

end IndexGeometry.TOP05.Tower

open CategoryTheory MonoidalCategory Limits HomotopicalAlgebra
open JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs AdvancedHomologicalAlgebra
namespace IndexGeometry.TOP05.Tower.Completed
open TheoriesSpec AdamsSpec IndexGeometry.TOP05.Sequential Couples TowerSpec
open OrthogonalComparison OrthogonalSpec ConvolutionSpec TowerRealizationSpec
open TowerRealization.FilteredSmash
open RealizationFiber (strictZeros coExists coDesc coZero coCof coTriangle)
open private epiQ from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealizationOverlap
universe u
set_option maxHeartbeats 1600000

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X Y W : Ho.{u}} {D : Resolution F X}
  {G : Resolution F Y} {H : Resolution F W}
  {I : TowerRealization.FilteredSmash.Calibration D}
  {J : TowerRealization.FilteredSmash.Calibration G}
  {K : TowerRealization.FilteredSmash.Calibration H}

section
/-! Quotients in a system of successively longer cofibrant models.
At level b take the quotient of row 0 by row b in the b-th model.
Refinement gives the maps to the earlier quotients. -/

variable (A : System I)
abbrev win (b : ℕ) := (A.win b).window (Nat.le_succ b)

abbrev path (b p s : ℕ) (e : p ≤ s) := TowerBoundary.descend (win A b) p s e

lemma path_comp (b p q s : ℕ) (h : p ≤ q) (k : q ≤ s) :
    path A b q s k ≫ path A b p q h = path A b p s (h.trans k) := by
  unfold path
  induction k with
  | refl => rw [TowerBoundary.descend_refl,Category.id_comp]
  | @step s k ih =>
    rw [TowerBoundary.descend_step _ q s k,Category.assoc,ih,TowerBoundary.descend_step _ p s (h.trans k)]

lemma path_input (b s : ℕ) (hs : s ≤ b) :
    orthQ.map (path A b 0 s (by omega)) ≫ ((win A b).a 0).hom =
      ((win A b).a s).hom ≫ toInput D s := by
  induction s with
  | zero =>
    unfold path
    rw [TowerBoundary.descend_refl,orthQ.map_id,Category.id_comp]
    exact (Category.comp_id _).symm
  | succ s ih =>
    erw [show path A b 0 (s+1) _ = (win A b).i s ≫ path A b 0 s (by omega) from
        TowerBoundary.descend_step _ _ _ _,orthQ.map_comp,Category.assoc,ih (by omega),
      ← Category.assoc,(win A b).arrow s hs,Category.assoc]
    rfl

structure Cut (A : System I) (b : ℕ) where
  Q : Sp.{u}
  q : (win A b).A 0 ⟶ Q
  cof : letI := P.model; SmashSpec.cofiber (path A b 0 b (by omega)) q

def cut (b : ℕ) : Cut A b := by
  letI := P.model
  letI := strictZeros.{u}
  have h := coExists _ ((win A b).cof b) (TowerBoundary.descend_cof (win A b) 0 b (by omega) le_rfl)
  exact ⟨_,h.choose_spec.choose,h.choose_spec.choose_spec⟩

lemma cutCof (b : ℕ) : cofObj P (cut A b).Q := by
  let := P.model
  exact coCof (cut A b).cof

abbrev aug (b : ℕ) : orthQ.obj ((win A b).A 0) ≅ X := (win A b).a 0
def proj (b : ℕ) := (aug A b).inv ≫ orthQ.map (cut A b).q

lemma cone (b : ℕ) : Triangle P (toInput D b) (proj A b) := by
  refine triangleIso ((win A b).a b).symm (aug A b).symm (Iso.refl _) ?_
    (Category.comp_id _) (coTriangle P (cut A b).cof)
  apply (cancel_epi ((win A b).a b).hom).mp
  erw [← Category.assoc,← path_input A b b le_rfl,Category.assoc,
    Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]

abbrev refineAt (b j : ℕ) : (win A (b+1)).A j ⟶ (win A b).A j :=
  letI := P.model
  (A.next b).π j

lemma refine_path (b p s : ℕ) (h : p ≤ s) :
    path A (b+1) p s h ≫ refineAt A b p = refineAt A b s ≫ path A b p s h := by
  let := P.model
  induction h with
  | refl => unfold path; rw [TowerBoundary.descend_refl,TowerBoundary.descend_refl,Category.id_comp,Category.comp_id]
  | @step s h ih =>
    unfold path at *
    rw [TowerBoundary.descend_step _ p s h,Category.assoc,ih,← Category.assoc,
      TowerBoundary.descend_step (win A b) p s h]
    erw [(A.next b).comm s,Category.assoc]

lemma drop_exists (b : ℕ) :
    ∃ d : (cut A (b+1)).Q ⟶ (cut A b).Q, (cut A (b+1)).q ≫ d = refineAt A b 0 ≫ (cut A b).q := by
  let := P.model
  let := strictZeros.{u}
  apply coDesc (cut A (b+1)).cof
  rw [← Category.assoc,refine_path,Category.assoc]
  unfold path
  rw [TowerBoundary.descend_step _ 0 b (by omega),Category.assoc,coZero (cut A b).cof,
    comp_zero,comp_zero]

def drop (b : ℕ) := (drop_exists A b).choose
lemma drop_q (b : ℕ) : (cut A (b+1)).q ≫ drop A b = refineAt A b 0 ≫ (cut A b).q :=
  (drop_exists A b).choose_spec

lemma proj_drop (b : ℕ) : proj A (b+1) ≫ orthQ.map (drop A b) = proj A b := by
  apply (cancel_epi (aug A (b+1)).hom).mp
  unfold proj
  rw [Category.assoc (aug A _).inv,Iso.hom_inv_id_assoc,← orthQ.map_comp,drop_q,orthQ.map_comp]
  have e : orthQ.map (refineAt A b 0) ≫ (aug A b).hom = (aug A (b+1)).hom :=
    A.frame.compat b 0
  rw [← e,Category.assoc,Iso.hom_inv_id_assoc]

def back (p : ℕ) : ∀ r j : ℕ, (win A (p+r)).A j ⟶ (win A p).A j
  | 0,_ => 𝟙 _
  | r+1,j => refineAt A (p+r) j ≫ back p r j

lemma back_path (p r i j : ℕ) (h : i ≤ j) :
    path A (p+r) i j h ≫ back A p r i = back A p r j ≫ path A p i j h := by
  induction r with
  | zero => simp [back]
  | succ r ih => erw [back,back,← Category.assoc,refine_path,Category.assoc,ih,Category.assoc]; rfl

lemma back_weak (p r j : ℕ) : orthWeak (back A p r j) := by
  let := P.model
  rw [← P.weak_eq]
  induction r with
  | zero => rw [back]; exact (weakEquivalences Sp).id_mem _
  | succ r ih => rw [back]; exact (weakEquivalences Sp).comp_mem _ _ ((A.next _).triv j).2 ih

def reduce (p : ℕ) : ∀ r, (cut A (p+r)).Q ⟶ (cut A p).Q
  | 0 => 𝟙 _
  | r+1 => drop A (p+r) ≫ reduce p r

lemma reduce_q (p r : ℕ) :
    (cut A (p+r)).q ≫ reduce A p r = back A p r 0 ≫ (cut A p).q := by
  induction r with
  | zero => simp [reduce,back]
  | succ r ih => erw [reduce,← Category.assoc,drop_q,Category.assoc,ih,back,Category.assoc]; rfl


open private squareQ from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealizationOverlap
lemma subquotient {C : Type*} [Category* C] [ModelCategory C] [HasZeroMorphisms C]
    {U V W L M N : C} {i : U ⟶ V} {j : V ⟶ W}
    {q : V ⟶ L} {r : W ⟶ M} {s : W ⟶ N} {l : L ⟶ M} {d : M ⟶ N}
    (hq : SmashSpec.cofiber i q) (hr : SmashSpec.cofiber (i ≫ j) r)
    (hs : SmashSpec.cofiber j s) (hl : q ≫ l = j ≫ r) (hd : r ≫ d = s) :
    SmashSpec.cofiber l d := by
  have sq : IsPushout j q r l := by
    apply IsPushout.of_left _ hl.symm (squareQ hq)
    rw [zero_comp]
    exact squareQ hr
  refine ⟨coCof hq, (cofibration_iff _).mpr ((cofibrations C).of_isPushout sq.flip
    ((cofibration_iff _).mp hs.2.1)),⊥_ C,initialIsInitial,0,0,?_⟩
  have := epiQ hq
  have zero : l ≫ d = (0 : L ⟶ ⊥_ C) ≫ 0 := by
    apply (cancel_epi q).mp
    rw [← Category.assoc,hl,Category.assoc,hd,coZero hs,zero_comp,comp_zero]
  apply IsPushout.of_top _ zero sq
  rw [comp_zero,hd]
  exact squareQ hs

lemma interval_triangle (p r : ℕ) {L : Sp.{u}}
    {v : (win A (p+r)).A p ⟶ L} {l : L ⟶ (cut A (p+r)).Q}
    (hv : letI := P.model; SmashSpec.cofiber (path A (p+r) p (p+r) (by omega)) v)
    (hl : v ≫ l = path A (p+r) 0 p (by omega) ≫ (cut A (p+r)).q) :
    Triangle P (orthQ.map l) (orthQ.map (reduce A p r)) := by
  let := P.model
  let := strictZeros.{u}
  obtain ⟨N,s,hs⟩ := coExists _ ((win A (p+r)).cof p)
    (TowerBoundary.descend_cof (win A (p+r)) 0 p (by omega) (by omega))
  obtain ⟨d,hd⟩ := coDesc (cut A (p+r)).cof s (by
    rw [← path_comp A (p+r) 0 p (p+r) (by omega) (by omega),Category.assoc,coZero hs,comp_zero])
  have hr := (cut A (p+r)).cof
  have hid := path_comp A (p+r) 0 p (p+r) (by omega) (by omega)
  have ht := coTriangle P (subquotient hv (by rw [hid]; exact hr) hs hl hd)
  obtain ⟨z,hz⟩ := RealizationOverlap.descend P hs (cut A p).cof _ _ (back_path A p r 0 p (by omega))
  have wz := RealizationOverlap.weak P hs (cut A p).cof _ _ (back_path A p r 0 p (by omega))
    z hz (back_weak A p r p) (back_weak A p r 0)
  have := orthWeak.Q_inverts _ wz
  have := epiQ hr
  have eq : d ≫ z = reduce A p r := by
    apply (cancel_epi (cut A (p+r)).q).mp
    erw [← Category.assoc,hd,hz,reduce_q]
  refine triangleIso (Iso.refl _) (Iso.refl _) (asIso (orthQ.map z)).symm
    (by simp) ?_ ht
  rw [← eq,orthQ.map_comp]
  simp

lemma incl_exists (p : ℕ) :
    ∃ l : (win A (p+1)).B p ⟶ (cut A (p+1)).Q,
      (win A (p+1)).p p ≫ l = path A (p+1) 0 p (by omega) ≫ (cut A (p+1)).q := by
  let := P.model
  let := strictZeros.{u}
  apply coDesc ((win A (p+1)).quotient p (by omega))
  rw [← Category.assoc]
  unfold path
  rw [← TowerBoundary.descend_step,coZero (cut A (p+1)).cof]

def incQ (p : ℕ) := (incl_exists A p).choose
lemma inc_q (p : ℕ) : (win A (p+1)).p p ≫ incQ A p =
    path A (p+1) 0 p (by omega) ≫ (cut A (p+1)).q := (incl_exists A p).choose_spec

def entry (p : ℕ) := ((win A (p+1)).b p).inv ≫ orthQ.map (incQ A p)
lemma factor (p : ℕ) :
    insert P R (stage F X p) ≫ entry A p = toInput D p ≫ proj A (p+1) := by
  apply (cancel_epi ((win A (p+1)).a p).hom).mp
  unfold entry proj
  erw [← Category.assoc,← (win A (p+1)).proj p (by omega),Category.assoc,
    Iso.hom_inv_id_assoc,← orthQ.map_comp,inc_q,orthQ.map_comp,← Category.assoc _ (toInput D p),
    ← path_input A _ p (by omega),Category.assoc,Iso.hom_inv_id_assoc]

lemma successive (p : ℕ) : Triangle P (entry A p) (orthQ.map (drop A p)) := by
  have hv := (win A (p+1)).quotient p (by omega)
  have eq : path A (p+1) p (p+1) (by omega) = (win A (p+1)).i p := by
    unfold path
    rw [TowerBoundary.descend_step _ p p le_rfl,TowerBoundary.descend_refl,Category.comp_id]
  rw [← eq] at hv
  have ht := interval_triangle A p 1 hv (inc_q A p)
  have e : reduce A p 1 = drop A p := by rw [reduce,reduce,Category.comp_id]; rfl
  rw [e] at ht
  exact triangleIso ((win A (p+1)).b p).symm (Iso.refl _) (Iso.refl _)
    (Category.comp_id _) (by simp) ht

def tower : Quotients D where
  obj p := orthQ.obj (cut A p).Q
  q := proj A
  cofiber := cone A
  down p := orthQ.map (drop A p)
  comm := proj_drop A
  incl := entry A
  factor := factor A
  successive := successive A

lemma tower_reduce (p r : ℕ) :
    AdamsSpec.descend (tower A) p r = orthQ.map (reduce A p r) := by
  induction r with
  | zero => erw [AdamsSpec.descend,reduce,orthQ.map_id]; rfl
  | succ r ih => erw [AdamsSpec.descend,reduce,orthQ.map_comp,ih]; rfl
end

section
variable (A : System I)
abbrev Interval (p b : ℕ) (h : p+1 ≤ b) := TowerBoundary.Long (win A b) p b h

lemma embed_exists {p b : ℕ} {h : p+1 ≤ b} (L : Interval A p b h) :
    ∃ v : L.Q ⟶ (cut A b).Q,
      L.incl ≫ v = path A b 0 p (by omega) ≫ (cut A b).q := by
  let := P.model
  let := strictZeros.{u}
  apply coDesc L.cof
  erw [← Category.assoc,path_comp A b 0 p b,coZero (cut A b).cof]

def embed {p b : ℕ} {h : p+1 ≤ b} (L : Interval A p b h) := (embed_exists A L).choose
lemma embed_incl {p b : ℕ} {h : p+1 ≤ b} (L : Interval A p b h) :
    L.incl ≫ embed A L = path A b 0 p (by omega) ≫ (cut A b).q :=
  (embed_exists A L).choose_spec

lemma interval {p b : ℕ} {h : p+1 ≤ b} (L : Interval A p b h)
    (r : ℕ) (e : b = p+r) :
    Triangle P (orthQ.map (embed A L)) (orthQ.map (eqToHom (by rw [e]) ≫ reduce A p r)) := by
  subst b
  rw [eqToHom_refl,Category.id_comp]
  exact interval_triangle A p r L.cof (embed_incl A L)

lemma back_layer (p t : ℕ) :
    ∃ d : (win A (p+1+t)).B p ⟶ (win A (p+1)).B p,
      (win A (p+1+t)).p p ≫ d = back A (p+1) t p ≫ (win A (p+1)).p p ∧
      orthQ.map d ≫ ((win A (p+1)).b p).hom = ((win A (p+1+t)).b p).hom := by
  let := P.model
  induction t with
  | zero =>
    refine ⟨𝟙 _, ?_,?_⟩
    · erw [back,Category.id_comp,Category.comp_id]
    · rw [orthQ.map_id,Category.id_comp]
  | succ t ih =>
    obtain ⟨v,hv,ev⟩ := ih
    obtain ⟨u,hu,eu⟩ := A.compare (p+1+t) p (by omega)
    refine ⟨u ≫ v,?_,?_⟩
    · erw [← Category.assoc,hu,Category.assoc,hv,back,Category.assoc]; rfl
    · erw [orthQ.map_comp,Category.assoc,ev,eu]; rfl

lemma embed_entry (p t : ℕ) (L : Interval A p (p+1+t) (by omega)) :
    orthQ.map (embed A L) ≫ AdamsSpec.descend (tower A) (p+1) t =
      (orthQ.map L.res ≫ ((win A (p+1+t)).b p).hom) ≫ entry A p := by
  let := P.model
  obtain ⟨d,hd,ed⟩ := back_layer A p t
  have := epiQ L.cof
  have e : embed A L ≫ reduce A (p+1) t = L.res ≫ d ≫ incQ A p := by
    apply (cancel_epi L.incl).mp
    rw [← Category.assoc,embed_incl,Category.assoc,reduce_q,
      ← Category.assoc L.incl,L.square,← Category.assoc _ d,hd,Category.assoc,inc_q,
      ← Category.assoc,back_path,Category.assoc]
  erw [tower_reduce,← orthQ.map_comp,e,orthQ.map_comp,orthQ.map_comp,← ed]
  simp only [entry,Category.assoc,Iso.hom_inv_id_assoc]
  rfl

open TowerBoundary (π layerIso stageIso hom_inv_apply inv_hom_apply)
def asHo (d : ℤ) (V : Sp.{u}) := ((piIso d).app V).symm

lemma asHo_nat (d : ℤ) {V T : Sp.{u}} (f : V ⟶ T) (x : (π d).obj V) :
    (asHo d T).hom ((π d).map f x) = (homotopy d).map (orthQ.map f) ((asHo d V).hom x) :=
  ConcreteCategory.congr_hom ((piIso d).inv.naturality f) x

variable (h : Laws I.model)

lemma entry_kills (p : ℕ) (n : ℤ) (a : (couple I.model h).E p n)
    (ha : (homotopy (-n)).map (entry A p) a = 0) :
    k (couple I.model h) p n a = 0 := by
  let U := win A (p+1)
  let := P.model
  let b := layerIso U p (-n)
  let x := b.inv a
  have xa : b.hom x = a := hom_inv_apply _ _
  have xe : (π (-n)).map (incQ A p) x = 0 := by
    apply ((ConcreteCategory.isIso_iff_bijective _).mp (asHo (-n) _).isIso_hom).1
    rw [map_zero,asHo_nat,← ha,← xa]
    change _ = (homotopy (-n)).map ((U.b p).inv ≫ orthQ.map (incQ A p))
      ((homotopy (-n)).map (U.b p).hom ((asHo (-n) (U.B p)).hom x))
    rw [Functor.map_comp,ConcreteCategory.comp_apply]
    exact congrArg (fun z => (homotopy (-n)).map (orthQ.map (incQ A p)) z)
      (inv_hom_apply ((homotopy (-n)).mapIso (U.b p)) _).symm
  obtain ⟨c⟩ := collapseExists P (cut A (p+1)).cof
  have w : U.i p ≫ path A (p+1) 0 p (by omega) = 𝟙 _ ≫ path A (p+1) 0 (p+1) (by omega) := by
    rw [Category.id_comp]; exact (TowerBoundary.descend_step U 0 p (by omega)).symm
  have e := TowerBoundary.δ_nat (U.collapse p (by omega)) c w (inc_q A p)
    I.model.hs (-n) (-(n+1)) (by omega)
  have d := ConcreteCategory.congr_hom e x
  rw [ConcreteCategory.comp_apply,xe,map_zero,CategoryTheory.Functor.map_id,Category.comp_id] at d
  have dx := ConcreteCategory.congr_hom
    (TowerBoundary.δ_window U p (by omega) (-n) (-(n+1)) (by omega)) x
  rw [ConcreteCategory.comp_apply,← d,map_zero] at dx
  change delta (I.model.cone p) I.model.hs I.model.e (-n) (-(n+1)) (by omega) a = 0
  rw [← xa]
  exact dx

lemma boundary_iff (p t : ℕ) (n : ℤ) (ht : p ≤ t) (a : (couple I.model h).E p n) :
    B (couple I.model h) t p n a ↔ (homotopy (-n)).map (entry A p) a = 0 := by
  have key (y : (couple I.model h).D p n) :
      B (couple I.model h) t p n (j (couple I.model h) p n y) ↔
      (homotopy (-n)).map (entry A p) (j (couple I.model h) p n y) = 0 := by
    rw [Symbols.stable h (by omega)]
    change _ ↔ (homotopy (-n)).map (entry A p)
      ((homotopy (-n)).map (insert P R (stage F X p)) y) = 0
    erw [← ConcreteCategory.comp_apply,← Functor.map_comp,factor,Functor.map_comp,
      ConcreteCategory.comp_apply,Adams.triangleExact (cone A (p+1)) (-n)]
    rfl
  constructor
  · rintro ⟨y,d,rfl⟩
    exact (key y).mp ⟨y,d,rfl⟩
  · intro e
    obtain ⟨y,rfl⟩ := (jk a).mp (entry_kills A h p n a e)
    exact (key y).mpr e
end

section
open TowerBoundary (π hom_inv_apply inv_hom_apply)
variable (A : System I) (h : Laws I.model)

lemma reduce_last (p t : ℕ) :
    reduce A (p+1) t ≫ drop A p =
      eqToHom (by rw [show p+1+t = p+(t+1) by omega]) ≫ reduce A p (t+1) := by
  induction t with
  | zero =>
    erw [reduce,reduce,reduce,Category.comp_id,Category.id_comp]
  | succ t ih =>
    have aux (i j : ℕ) (e : i = j) :
        drop A i ≫ eqToHom (by rw [e]) = eqToHom (by rw [e]) ≫ drop A j := by
      subst j; simp
    erw [reduce,Category.assoc,ih,← Category.assoc,
      aux (p+1+t) (p+(t+1)) (by omega),Category.assoc]

lemma above (p t : ℕ) (L : Interval A p (p+1+t) (by omega)) :
    Triangle P (orthQ.map (embed A L))
      (AdamsSpec.descend (tower A) (p+1) t ≫ (tower A).down p) := by
  have z := interval A L (t+1) (by omega)
  erw [← reduce_last A p t,orthQ.map_comp] at z
  rw [tower_reduce]
  exact z

lemma restrict_eq (p t : ℕ) (L : Interval A p (p+1+t) (by omega)) (n : ℤ)
    (x : (π (-n)).obj L.Q) :
    (L.segment h le_rfl n).restrict x =
    (homotopy (-n)).map (orthQ.map L.res ≫ ((win A (p+1+t)).b p).hom)
      ((asHo (-n) L.Q).hom x) := by
  rw [Functor.map_comp,ConcreteCategory.comp_apply]
  exact congrArg ((homotopy (-n)).map ((win A (p+1+t)).b p).hom) (asHo_nat _ _ x)

lemma observe (p t : ℕ) (L : Interval A p (p+1+t) (by omega)) (n : ℤ)
    (x : (π (-n)).obj L.Q) :
    (homotopy (-n)).map (AdamsSpec.descend (tower A) (p+1) t)
      ((homotopy (-n)).map (orthQ.map (embed A L)) ((asHo (-n) L.Q).hom x)) =
    (homotopy (-n)).map (entry A p) ((L.segment h le_rfl n).restrict x) := by
  erw [← ConcreteCategory.comp_apply,← Functor.map_comp,embed_entry,Functor.map_comp _ _ (entry A p),
    ConcreteCategory.comp_apply,restrict_eq]
  rfl

lemma cycle_iff (p t : ℕ) (n : ℤ) (a : (couple I.model h).E p n) :
    Z (couple I.model h) t p n a ↔ ∃ w,
      (homotopy (-n)).map (AdamsSpec.descend (tower A) (p+1) t) w =
        (homotopy (-n)).map (entry A p) a := by
  obtain ⟨L⟩ := TowerBoundary.longExists (win A (p+1+t)) p (p+1+t) (by omega) le_rfl
  let T := L.segment h le_rfl n
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨x,ex,_⟩ := T.represent a v hv
    exact ⟨_,(observe A h p t L n x).trans (congrArg ((homotopy (-n)).map (entry A p)) ex)⟩
  · rintro ⟨w,hw⟩
    have e : (homotopy (-n)).map (AdamsSpec.descend (tower A) (p+1) t ≫ (tower A).down p) w = 0 := by
      rw [Functor.map_comp,ConcreteCategory.comp_apply,hw]
      exact (Adams.triangleExact (successive A p) _ _).mpr ⟨a,rfl⟩
    obtain ⟨y,rfl⟩ := (Adams.triangleExact (above A p t L) (-n) _).mp e
    let x := (asHo (-n) L.Q).inv y
    have e' := observe A h p t L n x
    unfold x at e'
    erw [hom_inv_apply,hw] at e'
    have zb : B (couple I.model h) (p+t) p n (T.restrict x - a) := by
      apply (boundary_iff A h p _ n (by omega) _).mpr
      erw [map_sub]
      exact sub_eq_zero.mpr e'.symm
    have z : Z (couple I.model h) (p+t) p n (T.restrict x - a) :=
      (nested _ _ _ _ _).2.2 zb
    have mono (r : ℕ) (hr : t ≤ r) :
        Z (couple I.model h) r p n (T.restrict x - a) →
        Z (couple I.model h) t p n (T.restrict x - a) := by
      induction hr with
      | refl => exact id
      | step _ ih => exact fun e => ih ((nested _ _ _ _ _).1 e)
    have z' : Z (couple I.model h) t p n (T.restrict x) := ⟨_,T.natural x⟩
    simpa only [sub_sub_cancel] using Zsub z' (mono _ (by omega : t ≤ p+t) z)
end

section
open Multiplication (Data Detects)
variable (V : Data D)

lemma res_step (s : ℕ) : V.res (s+1) ≫ V.quot.down s = V.res s := by
  let := V.lim.add
  have e := congrArg (fun f => f ≫ V.lim.pr s) (triangleZero V.lim.limit)
  rw [Category.assoc,V.lim.formula,Preadditive.comp_sub,zero_comp] at e
  rw [Multiplication.Data.res,Category.assoc]
  exact (sub_eq_zero.mp e).symm

lemma res_desc (p t : ℕ) : V.res (p+t) ≫ AdamsSpec.descend V.quot p t = V.res p := by
  induction t with
  | zero => exact Category.comp_id _
  | succ t ih =>
    erw [AdamsSpec.descend,← Category.assoc,res_step,ih]

lemma filtered_iff (p : ℕ) (n : ℤ) (x : group V.lim.target (-n)) :
    x ∈ filtration V.lim (-n) p ↔ ∃ a, Detects V p n x a := by
  have e := Adams.triangleExact (V.quot.successive p) (-n) ((homotopy (-n)).map (V.res (p+1)) x)
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,res_step] at e
  exact e

def Cycles : Prop := ∀ (p t : ℕ) (n : ℤ) (a : V.cpl.E p n),
    Z V.cpl t p n a ↔ ∃ w, (homotopy (-n)).map (AdamsSpec.descend V.quot (p+1) t) w =
      (homotopy (-n)).map (V.quot.incl p) a
def Boundaries : Prop := ∀ (p t : ℕ) (n : ℤ), p ≤ t → ∀ a : V.cpl.E p n,
    B V.cpl t p n a ↔ (homotopy (-n)).map (V.quot.incl p) a = 0

variable (cy : Cycles V) (bd : Boundaries V)
include cy in
lemma survives {p : ℕ} {n : ℤ} {x : group V.lim.target (-n)} {a : V.cpl.E p n}
    (e : Detects V p n x a) (t : ℕ) : Z V.cpl t p n a := by
  apply (cy p t n a).mpr
  refine ⟨(homotopy (-n)).map (V.res (p+1+t)) x,?_⟩
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,res_desc]
  exact e.symm

include cy bd in
lemma toPage (p t : ℕ) (n : ℤ) (ht : p ≤ t) :
    ∃ σ : V.piece p n →+ (V.pages.page t p n).G, Function.Injective σ ∧
      ∀ (x : filtration V.lim (-n) p) a, Detects V p n x a →
        ∃ ha, σ (V.cls p n x) = (V.pages.page t p n).cls a ha := by
  let R := V.pages.page t p n
  let f : V.cpl.E p n →+ group (V.quot.obj (p+1)) (-n) :=
    ((homotopy (-n)).map (V.quot.incl p)).hom
  let g := ((homotopy (-n)).map (V.res (p+1))).hom
  let rel := fun (x : filtration V.lim (-n) p) (z : R.G) =>
    ∃ (a : V.cpl.E p n) (ha : Z V.cpl t p n a), f a = g x ∧ R.cls a ha = z
  have tot (x : filtration V.lim (-n) p) : ∃ z, rel x z := by
    obtain ⟨a,ha⟩ := (filtered_iff V p n x).mp x.property
    exact ⟨_,a,survives V cy ha t,ha,rfl⟩
  have sub : ∀ x y z w, rel x z → rel y w → rel (x-y) (z-w) := by
    rintro x y _ _ ⟨a,ha,ea,rfl⟩ ⟨b,hb,eb,rfl⟩
    refine ⟨a-b,Zsub ha hb,?_,R.minus a b ha hb⟩
    rw [map_sub,ea,eb,← map_sub]
    rfl
  have ker : ∀ z, rel 0 z → z = 0 := by
    rintro _ ⟨a,ha,ea,rfl⟩
    rw [R.zero,bd p t n ht]
    exact ea.trans (map_zero g)
  obtain ⟨s,hs⟩ := Couples.descend rel tot sub ker
  have criterion (x : filtration V.lim (-n) p) :
      s x = 0 ↔ x.val ∈ filtration V.lim (-n) (p+1) := by
    obtain ⟨_,a,ha,ea,rfl⟩ := tot x
    rw [hs x _ ⟨a,ha,ea,rfl⟩,R.zero,bd p t n ht]
    exact (congrArg (· = 0) ea : (f a = 0) = (g x = 0)) |>.to_iff
  let s' := QuotientAddGroup.lift ((filtration V.lim (-n) (p+1)).comap
    (filtration V.lim (-n) p).subtype) s (fun x hx => (criterion x).mpr hx)
  refine ⟨s',?_,fun x a e => ⟨survives V cy e t,hs x _ ⟨a,_,e,rfl⟩⟩⟩
  intro x y e
  apply sub_eq_zero.mp
  have aux : ∀ z, s' z = 0 → z = 0 := by
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H z => exact fun hz => (QuotientAddGroup.eq_zero_iff _).mpr ((criterion z).mp hz)
  exact aux _ (by rw [map_sub,e,sub_self])

include cy bd in
lemma symbolsExist : Nonempty (Multiplication.Symbols V) := by
  choose σ hσ using toPage V cy bd
  refine ⟨⟨cy,bd,σ,fun p t n ht => (hσ p t n ht).1,?_,
    fun p t n ht => (hσ p t n ht).2,?_⟩⟩
  · intro p n x
    obtain ⟨a,e⟩ := (filtered_iff V p n x).mp x.property
    exact ⟨a,e,survives V cy e⟩
  · intro strong p t n ht a ha
    have perm : permanent V.quot (-n) p ((homotopy (-n)).map (V.quot.incl p) a) :=
      ⟨⟨a,rfl⟩,fun r => (cy p r n a).mp (ha r)⟩
    obtain ⟨x,hx,ex⟩ := ((strong.2 (-n)).2.2.2.2 p _).mp perm
    obtain ⟨_,e⟩ := (hσ p t n ht).2 ⟨x,hx⟩ a ex.symm
    exact ⟨_,e⟩

variable (A : System I)
def data : Data D :=
  let h := I.laws Tower.construction
  ⟨I.model,h,(prove_construction (couple I.model h)).2.2.some,tower A,(completion (tower A)).some⟩

def views : Multiplication.Symbols (data A) :=
  (symbolsExist (data A) (cycle_iff A (data A).laws) (boundary_iff A (data A).laws)).some
end

open DerivedSmash
variable {A : System I} {B' : System J} {O : Prepared H} {C : System O.K}
  {m : smash P X Y ⟶ W} {L : Prescribed A B' O m} (V : Windows L C)

section
/-! Products on finite quotients. For comparing consecutive windows
first divide by the entire filtered smash in degree k. This quotient
itself receives the smash of the two k-th quotients. -/
section Diag
variable (A B')

def diagonal (N n : ℕ) : Sp.{u} :=
  letI := P.model
  letI := P.strict
  (A.diagonalAt B' N n).obj

def edge (N n : ℕ) : diagonal A B' N (n+1) ⟶ diagonal A B' N n :=
  letI := P.model
  letI := P.strict
  lowerMap (A.diagonalAt B' N (n+1)) (A.diagonalAt B' N n)

def baseMap (N : ℕ) : ∀ n, diagonal A B' N n ⟶ diagonal A B' N 0
  | 0 => 𝟙 _
  | n+1 => edge A B' N n ≫ baseMap N n

lemma baseMap_cof (N n : ℕ) (h : n ≤ N) : letI := P.model; Cofibration (baseMap A B' N n) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  induction n with
  | zero => rw [baseMap]; infer_instance
  | succ n ih =>
    have c : Cofibration (edge A B' N n) :=
      lower_cof box (by omega : n < N+1) (A.diagonalAt B' N (n+1)) (A.diagonalAt B' N n)
    have := ih (by omega)
    rw [baseMap]; infer_instance

lemma baseMap_cell (N n p q : ℕ) (e : p+q=n) :
    letI := P.model
    letI := P.strict
    (A.diagonalAt B' N n).ι p q (by omega) e ≫ baseMap A B' N n =
      (path A N 0 p (by omega) ⊗ₘ path B' N 0 q (by omega)) ≫
        (A.diagonalAt B' N 0).ι 0 0 (by omega) rfl := by
  let := P.model
  let := P.strict
  induction n generalizing p q with
  | zero =>
    have : p = 0 := by omega
    subst p
    have : q = 0 := by omega
    subst q
    unfold path
    erw [TowerBoundary.descend_refl,TowerBoundary.descend_refl,id_tensorHom_id,
      Category.id_comp,baseMap,Category.comp_id]
  | succ n ih =>
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        erw [baseMap,← Category.assoc]
        unfold edge
        erw [lower_snd _ _ 0 q (by omega),Category.assoc,ih 0 q (by omega),
          ← Category.assoc,whiskerLeft_comp_tensorHom]
        unfold path
        erw [TowerBoundary.descend_step _ 0 q (by omega)]; rfl
    | succ p =>
      erw [baseMap,← Category.assoc]
      unfold edge
      erw [lower_fst _ _ p q (by omega),Category.assoc,ih p q (by omega),
        ← Category.assoc,whiskerRight_comp_tensorHom]
      unfold path
      erw [TowerBoundary.descend_step _ 0 p (by omega)]; rfl

lemma change_base (N n : ℕ) : letI := P.model
    letI := P.strict
    baseMap A B' (N+1) n ≫ A.reduce B' N 0 = A.reduce B' N n ≫ baseMap A B' N n := by
  let := P.model
  let := P.strict
  induction n with
  | zero => erw [baseMap,baseMap,Category.id_comp]
  | succ n ih =>
    erw [baseMap,baseMap,Category.assoc,ih,← Category.assoc]
    unfold edge System.reduce
    erw [lower_change,Category.assoc]

lemma toDiagonal (N : ℕ) {Q : Sp.{u}} {q : diagonal A B' N 0 ⟶ Q}
    (h : letI := P.model; SmashSpec.cofiber (baseMap A B' N N) q) :
    letI := P.model
    letI := P.strict
    ∃ g : (cut A N).Q ⊗ (cut B' N).Q ⟶ Q,
      ((cut A N).q ⊗ₘ (cut B' N).q) ≫ g = (A.diagonalAt B' N 0).ι 0 0 (by omega) rfl ≫ q := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  refine bothDesc box (cut A N).cof (cut B' N).cof _ ?_ ?_
  · have e := baseMap_cell A B' N N N 0 rfl
    unfold path at e
    erw [TowerBoundary.descend_refl (win B' N),tensorHom_id] at e
    erw [← Category.assoc,← e,Category.assoc,coZero h,comp_zero]
  · have e := baseMap_cell A B' N N 0 N (by omega)
    unfold path at e
    erw [TowerBoundary.descend_refl (win A N),id_tensorHom] at e
    erw [← Category.assoc,← e,Category.assoc,coZero h,comp_zero]
end Diag

lemma window_base (N n : ℕ) (hn : n ≤ N) :
    letI := P.model
    letI := P.strict
    baseMap A B' N n ≫ V.g N 0 = V.g N n ≫ path C N 0 n (by omega) := by
  let := P.model
  let := P.strict
  induction n with
  | zero => unfold path; erw [baseMap,TowerBoundary.descend_refl,Category.id_comp]
  | succ n ih =>
    erw [baseMap,Category.assoc,ih (by omega),← Category.assoc,V.comm N n hn,Category.assoc]

lemma finite_pair (N : ℕ) : letI := P.model
    letI := P.strict
    ∃ g : (cut A N).Q ⊗ (cut B' N).Q ⟶ (cut C N).Q,
      ((cut A N).q ⊗ₘ (cut B' N).q) ≫ g = V.cell N 0 0 ≫ (cut C N).q := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  obtain ⟨g,e,_⟩ := descendCell box (cut A N).cof (cut B' N).cof (cut C N).cof
    (V.cell N 0 0) _ _
    (TowerBoundary.leftLong (T := V.realized) (V.strict N) 0 0 N N (by omega) (by omega) le_rfl)
    (TowerBoundary.rightLong (T := V.realized) (V.strict N) 0 0 N N (by omega) (by omega) le_rfl)
  exact ⟨g,e⟩

def finiteMap (N : ℕ) := (finite_pair V N).choose

lemma finite_q (N : ℕ) : letI := P.model
    letI := P.strict
    ((cut A N).q ⊗ₘ (cut B' N).q) ≫ finiteMap V N = V.cell N 0 0 ≫ (cut C N).q :=
  (finite_pair V N).choose_spec
end

section
lemma agree_base (N k : ℕ) : letI := P.model
    letI := P.strict
    ∀ (f g : diagonal A B' N 0 ⟶ (win C k).A 0)
      (a b : diagonal A B' N N ⟶ (win C k).A k),
    baseMap A B' N N ≫ f = a ≫ path C k 0 k (by omega) →
    baseMap A B' N N ≫ g = b ≫ path C k 0 k (by omega) →
    a ≫ (C.win k).r.π k = b ≫ (C.win k).r.π k →
    f ≫ (C.win k).r.π 0 = g ≫ (C.win k).r.π 0 →
    ∀ d d' : (cut A N).Q ⊗ (cut B' N).Q ⟶ (cut C k).Q,
      ((cut A N).q ⊗ₘ (cut B' N).q) ≫ d =
        (A.diagonalAt B' N 0).ι 0 0 (by omega) rfl ≫ f ≫ (cut C k).q →
      ((cut A N).q ⊗ₘ (cut B' N).q) ≫ d' =
        (A.diagonalAt B' N 0).ι 0 0 (by omega) rfl ≫ g ≫ (cut C k).q →
      orthQ.map d = orthQ.map d' := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  intro f g a b w w' ea ef d d' hd hd'
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  have c : IsCofibrant (diagonal A B' N N) :=
    (union_built (A.win N).S (B'.win N).S N).cof box (by omega)
  obtain ⟨Q,q,hq⟩ := coExists _ c (baseMap_cof A B' N N le_rfl)
  obtain ⟨x,hx⟩ := toDiagonal A B' N hq
  obtain ⟨u,hu⟩ := RealizationOverlap.descend P hq (cut C k).cof _ _ w
  obtain ⟨v,hv⟩ := RealizationOverlap.descend P hq (cut C k).cof _ _ w'
  let Y := C.win k
  have aux (n : ℕ) : ∃ j : O.K.T n ⟶ O.K.T 0,
      path C k 0 n (by omega) ≫ Y.r.π 0 = Y.r.π n ≫ j := by
    induction n with
    | zero =>
      refine ⟨𝟙 _,?_⟩
      unfold path
      erw [TowerBoundary.descend_refl,Category.id_comp]
    | succ n ih =>
      obtain ⟨j,hj⟩ := ih
      refine ⟨O.K.i n ≫ j,?_⟩
      unfold path at *
      erw [TowerBoundary.descend_step _ 0 n (by omega),Category.assoc,hj,
        ← Category.assoc,Y.r.comm n,Category.assoc]
  obtain ⟨j,hj⟩ := aux k
  have eq := RealizationOverlap.agree P hq (cut C k).cof j _ _ (Y.r.triv k) (Y.r.triv 0)
    hj a f w b g w' ea ef u v hu hv
  have := tensorEpi box (cut A N).cof (cut B' N).cof
  have e : d = x ≫ u := by
    apply (cancel_epi ((cut A N).q ⊗ₘ (cut B' N).q)).mp
    erw [hd,← Category.assoc _ x,hx,Category.assoc,hu]; rfl
  have e' : d' = x ≫ v := by
    apply (cancel_epi ((cut A N).q ⊗ₘ (cut B' N).q)).mp
    erw [hd',← Category.assoc _ x,hx,Category.assoc,hv]; rfl
  rw [e,e',orthQ.map_comp,orthQ.map_comp,eq]

lemma transition_strict (p : ℕ) : letI := P.model
    letI := P.strict
    orthQ.map (finiteMap V (p+1) ≫ drop C p) =
      orthQ.map ((drop A p ⊗ₘ drop B' p) ≫ finiteMap V p) := by
  let := P.model
  let := P.strict
  let i := edge A B' (p+1) p
  let f := fun n => V.g (p+1) n ≫ refineAt C p n
  let g := fun n => A.reduce B' p n ≫ V.g p n
  refine agree_base (A := A) (B' := B') (C := C) (p+1) p
    (f 0) (g 0) (i ≫ f p) (i ≫ g p) ?_ ?_ ?_ (V.same p 0 (by omega)) _ _ ?_ ?_
  · unfold f i
    erw [baseMap,Category.assoc,← Category.assoc (baseMap A B' (p+1) p) (V.g (p+1) 0),
      window_base V (p+1) p (by omega),Category.assoc (V.g _ _),refine_path,
      Category.assoc,Category.assoc]
    rfl
  · unfold g i
    erw [baseMap,Category.assoc,← Category.assoc (baseMap A B' (p+1) p) (A.reduce B' p 0),change_base,
      Category.assoc (A.reduce ..),window_base V p p le_rfl,Category.assoc,Category.assoc]
    rfl
  · exact (Category.assoc i (f p) _).trans ((congrArg (i ≫ ·) (V.same p p le_rfl)).trans (Category.assoc i (g p) _).symm)
  · erw [← Category.assoc,finite_q,Category.assoc,drop_q]
    unfold Windows.cell f
    erw [Category.assoc,Category.assoc (V.g _ _)]
  · erw [← Category.assoc,tensorHom_comp_tensorHom,drop_q,drop_q,← tensorHom_comp_tensorHom,
      Category.assoc,finite_q]
    unfold Windows.cell g System.reduce
    erw [Category.assoc (change ..),← Category.assoc (Patch.ι ..) (change ..),ι_change]
    simp only [Category.assoc]
    rfl
end

section
def quotientMap (p : ℕ) : smash P ((tower A).obj p) ((tower B').obj p) ⟶ (tower C).obj p :=
  (tensorComparison P (cutCof A p) (cutCof B' p)).hom ≫ orthQ.map (finiteMap V p)

lemma transition (p : ℕ) : letI := P.derived
    quotientMap V (p+1) ≫ (tower C).down p =
      ((tower A).down p ⊗ₘ (tower B').down p) ≫ quotientMap V p := by
  let := P.derived
  let := P.strict
  change (_ ≫ orthQ.map (finiteMap V (p+1))) ≫ orthQ.map (drop C p) =
    (orthQ.map (drop A p) ⊗ₘ orthQ.map (drop B' p)) ≫
      (tensorComparison P (cutCof A p) (cutCof B' p)).hom ≫ orthQ.map (finiteMap V p)
  erw [Category.assoc,← orthQ.map_comp,transition_strict,orthQ.map_comp,
    ← Category.assoc _ (tensorComparison P (cutCof A p) _).hom,
    tensorNat P (cutCof A (p+1)) (cutCof B' (p+1)),Category.assoc]

lemma zero_cell (p : ℕ) : letI := P.derived
    (tensorComparison P ((win A p).cof 0) ((win B' p).cof 0)).hom ≫
      orthQ.map (V.cell p 0 0) ≫ (aug C p).hom =
      ((aug A p).hom ⊗ₘ (aug B' p).hom) ≫ m := by
  let := P.derived
  have e := (V.strict p).stages 0 0 (by omega)
  have hw : V.pair.w 0 0 = m := L.lift.base
  erw [hw] at e
  exact e

lemma under (p : ℕ) : letI := P.derived
    ((tower A).q p ⊗ₘ (tower B').q p) ≫ quotientMap V p = m ≫ (tower C).q p := by
  let := P.derived
  let := P.strict
  apply (cancel_epi (tensorIso (aug A p) (aug B' p)).hom).mp
  change ((aug A p).hom ⊗ₘ (aug B' p).hom) ≫ (proj A p ⊗ₘ proj B' p) ≫ quotientMap V p =
    ((aug A p).hom ⊗ₘ (aug B' p).hom) ≫ m ≫ proj C p
  unfold proj quotientMap
  erw [← Category.assoc,tensorHom_comp_tensorHom,Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc,← Category.assoc,
    tensorNat P ((win A p).cof 0) ((win B' p).cof 0),Category.assoc,
    ← orthQ.map_comp,finite_q,orthQ.map_comp,← Category.assoc _ m,← zero_cell V p]
  erw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]
  rfl

open Multiplication (Data)

lemma assembleLimit {T : Quotients H} (U : Completion T) {Z : Ho.{u}}
    (f : ∀ p, Z ⟶ T.obj p) (e : ∀ p, f (p+1) ≫ T.down p = f p) :
    ∃ g : Z ⟶ U.target, ∀ p, g ≫ U.into ≫ U.pr p = f p := by
  let := U.add
  obtain ⟨q,hq,_⟩ := U.product Z f
  have z : q ≫ U.diff = 0 := by
    apply (U.product Z (fun _ => 0)).unique
    · intro p
      rw [Category.assoc,U.formula,Preadditive.comp_sub,← Category.assoc,hq,hq,e,sub_self]
    · intro p; exact zero_comp
  obtain ⟨g,hg⟩ := TowerRealization.liftTriangle U.limit q z
  exact ⟨g,fun p => by rw [← Category.assoc,hg,hq]⟩

lemma completed (U : Data D) (T : Data G) (R : Data H)
    (z : ∀ p, smash P (U.quot.obj p) (T.quot.obj p) ⟶ R.quot.obj p)
    (e : letI := P.derived; ∀ p, z (p+1) ≫ R.quot.down p =
      (U.quot.down p ⊗ₘ T.quot.down p) ≫ z p) :
    letI := P.derived
    ∃ f : U.lim.target ⊗ T.lim.target ⟶ R.lim.target,
      ∀ p, f ≫ R.res p = (U.res p ⊗ₘ T.res p) ≫ z p := by
  let := P.derived
  apply assembleLimit R.lim (fun p => (U.res p ⊗ₘ T.res p) ≫ z p)
  intro p
  erw [Category.assoc,e,← Category.assoc,tensorHom_comp_tensorHom,res_step,res_step]
end

section
lemma cell_base (p q N : ℕ) (h : p+q ≤ N) : letI := P.model
    letI := P.strict
    (path A N 0 p (by omega) ⊗ₘ path B' N 0 q (by omega)) ≫ V.cell N 0 0 =
      V.cell N p q ≫ path C N 0 (p+q) (by omega) := by
  let := P.model
  let := P.strict
  unfold Windows.cell
  erw [← Category.assoc,← baseMap_cell A B' N (p+q) p q rfl,
    Category.assoc,window_base V N (p+q) h,Category.assoc]
  rfl

lemma entry_product_strict (p q : ℕ)
    (U : Interval A p (p+q+1) (by omega)) (T : Interval B' q (p+q+1) (by omega)) :
    letI := P.model
    letI := P.strict
    (embed A U ⊗ₘ embed B' T) ≫ finiteMap V (p+q+1) =
      (U.res ⊗ₘ T.res) ≫ V.d (p+q+1) p q ≫ incQ C (p+q) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := strictZeros.{u}
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  have := tensorEpi box U.cof T.cof
  apply (cancel_epi (U.incl ⊗ₘ T.incl)).mp
  erw [← Category.assoc,tensorHom_comp_tensorHom,embed_incl A U,embed_incl B' T,
    ← tensorHom_comp_tensorHom,Category.assoc,finite_q,
    ← Category.assoc _ (V.cell ..),cell_base V p q _ (by omega),Category.assoc,
    ← Category.assoc (U.incl ⊗ₘ T.incl),tensorHom_comp_tensorHom,U.square,T.square,
    ← Category.assoc _ (V.d ..),V.quot _ _ _ (by omega),Category.assoc _ _ (incQ ..),inc_q C]
  rfl

def topMap (A : System I) {p b : ℕ} {e : p+1 ≤ b} (T : Interval A p b e) :=
  orthQ.map T.res ≫ ((win A b).b p).hom

lemma entry_product (p q : ℕ)
    (U : Interval A p (p+q+1) (by omega)) (T : Interval B' q (p+q+1) (by omega)) :
    letI := P.derived
    (orthQ.map (embed A U) ⊗ₘ orthQ.map (embed B' T)) ≫ quotientMap V (p+q+1) =
      (topMap A U ⊗ₘ topMap B' T) ≫ V.pair.q p q ≫ entry C (p+q) := by
  let := P.model
  let := P.strict
  let := P.derived
  let n := p+q+1
  have u : cofObj P U.Q := coCof U.cof
  have v : cofObj P T.Q := coCof T.cof
  have a := (V.strict n).layers p q (by omega)
  unfold quotientMap topMap entry
  erw [← Category.assoc,tensorNat P u v,Category.assoc,← orthQ.map_comp,entry_product_strict,
    orthQ.map_comp,orthQ.map_comp,← Category.assoc,← tensorNat P u v ((win A n).cofB p)
      ((win B' n).cofB q),Category.assoc,
    ← tensorHom_comp_tensorHom (orthQ.map U.res),Category.assoc,
    ← Category.assoc _ (V.pair.q p q),← a]
  erw [Category.assoc,Category.assoc (orthQ.map (V.d ..)),Iso.hom_inv_id_assoc]
  rfl

/-- Lift a filtered class to the long interval ending at b. Its projection
to the bottom layer represents the class modulo the next filtration. -/
lemma representative (A : System I) (S : SphereSystem P) (p b : ℕ) (e : p+1 ≤ b)
    (U : Interval A p b e) (n : ℤ) (f : S.S (-n) ⟶ (data A).lim.target)
    (hf : (homotopy (-n)).map f (S.a _) ∈ filtration (data A).lim (-n) p) :
    ∃ g : S.S (-n) ⟶ orthQ.obj U.Q,
      g ≫ orthQ.map (embed A U) = f ≫ (data A).res b ∧
      Multiplication.Detects (data A) p n ((homotopy (-n)).map f (S.a _))
        ((homotopy (-n)).map (g ≫ topMap A U) (S.a _)) := by
  obtain ⟨t,rfl⟩ : ∃ t, b = p+1+t := ⟨b-(p+1),by omega⟩
  let X := data A
  let d := homotopy.{u} (-n)
  have weak : d.map (AdamsSpec.descend X.quot (p+1) t ≫ X.quot.down p)
      (d.map (f ≫ X.res (p+1+t)) (S.a _)) = 0 := by
    erw [← ConcreteCategory.comp_apply,← d.map_comp,Category.assoc,← Category.assoc _ (AdamsSpec.descend ..),
      res_desc,res_step,d.map_comp,ConcreteCategory.comp_apply]
    exact hf
  obtain ⟨z,hz⟩ := (Adams.triangleExact (above A p t U) (-n) _).mp weak
  obtain ⟨g,rfl⟩ := (S.universal (-n) _).2 z
  have eq : g ≫ orthQ.map (embed A U) = f ≫ X.res (p+1+t) := by
    apply (S.universal (-n) _).1
    exact (TowerBoundary.evalComp _ _ _ _).trans hz
  refine ⟨g,eq,?_⟩
  change d.map (entry A p) (d.map (g ≫ topMap A U) (S.a _)) =
    d.map (X.res (p+1)) (d.map f (S.a _))
  erw [← ConcreteCategory.comp_apply,← d.map_comp,Category.assoc,
    ← embed_entry A p t U,← Category.assoc,eq,Category.assoc,res_desc,
    d.map_comp,ConcreteCategory.comp_apply]
end

section
open Multiplication (Data Detects)
open Products

abbrev Bilinear (U : Data D) (T : Data G) (R : Data H) :=
  ∀ n l : ℤ, group U.lim.target (-n) →+ group T.lim.target (-l) →+ group R.lim.target (-(n+l))

def Compatible (U : Data D) (T : Data G) (R : Data H)
    (μ : Layers U.cpl T.cpl R.cpl) (f : Bilinear U T R) : Prop :=
  ∀ (p q : ℕ) (n l : ℤ) (x : filtration U.lim (-n) p) (y : filtration T.lim (-l) q),
    ∃ a b, Detects U p n x a ∧ Detects T q l y b ∧
      Detects R (p+q) (n+l) (f n l x y) (μ p q n l (p+q : ℕ) (n+l) (by omega) rfl a b)

open TowerBoundarySpec in
lemma detection (S : SphereSystem P)
    (μ : Layers (data A).cpl (data B').cpl (data C).cpl)
    (rep : Represents S V.realized (data A).laws (data B').laws (data C).laws μ)
    (g : smash P (data A).lim.target (data B').lim.target ⟶ (data C).lim.target)
    (hg : letI := P.derived; ∀ p, g ≫ (data C).res p =
      ((data A).res p ⊗ₘ (data B').res p) ≫ quotientMap V p)
    (f : Bilinear (data A) (data B') (data C))
    (hf : letI := P.derived
          ∀ n l (a : S.S (-n) ⟶ (data A).lim.target) (b : S.S (-l) ⟶ (data B').lim.target),
            f n l ((homotopy _).map a (S.a _)) ((homotopy _).map b (S.a _)) =
              (homotopy _).map ((a ⊗ₘ b) ≫ g) (generator S n l)) :
    Compatible (data A) (data B') (data C) μ f := by
  let := P.derived
  intro p q n l x y
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  obtain ⟨a,rfl⟩ := (S.universal (-n) _).2 x
  obtain ⟨b,rfl⟩ := (S.universal (-l) _).2 y
  let N := p+q+1
  obtain ⟨U⟩ := TowerBoundary.longExists (win A N) p N (by omega) le_rfl
  obtain ⟨T⟩ := TowerBoundary.longExists (win B' N) q N (by omega) le_rfl
  obtain ⟨u,eu,hu⟩ := representative A S p N (by omega) U n a hx
  obtain ⟨v,ev,hv⟩ := representative B' S q N (by omega) T l b hy
  refine ⟨_,_,hu,hv,?_⟩
  unfold Multiplication.Detects
  dsimp only
  erw [rep.raw,hf,← TowerBoundary.evalComp _ _ _ (generator S n l),
    ← TowerBoundary.evalComp _ ((a ⊗ₘ b) ≫ g) _ (generator S n l)]
  apply congrArg (fun z => (homotopy (-(n+l))).map z (generator S n l))
  erw [Category.assoc _ g,hg,← Category.assoc (a ⊗ₘ b),tensorHom_comp_tensorHom,
    ← eu,← ev,← tensorHom_comp_tensorHom u,Category.assoc,Category.assoc,
    ← tensorHom_comp_tensorHom u v,Category.assoc (u ⊗ₘ v) _ (quotientMap V _),entry_product V p q U T]
  rfl

section Graded
variable {U : Data D} {T : Data G} {Q : Data H}
  {μ : Layers U.cpl T.cpl Q.cpl} {f : Bilinear U T Q}
  (e : Compatible U T Q μ f)
include e

lemma closed (p q : ℕ) (n l : ℤ) (x : filtration U.lim (-n) p) (y : filtration T.lim (-l) q) :
    f n l x y ∈ filtration Q.lim (-(n+l)) (p+q) := by
  obtain ⟨_,_,_,_,a⟩ := e p q n l x y
  exact (filtered_iff Q _ _ _).mpr ⟨_,a⟩

lemma graded (p q : ℕ) (n l : ℤ) :
    ∃ ν : U.piece p n →+ T.piece q l →+ Q.piece (p+q) (n+l),
      ∀ x y, ν (U.cls p n x) (T.cls q l y) =
        Q.cls (p+q) (n+l) ⟨_,closed e p q n l x y⟩ := by
  apply GradedProof.descendPair _ _ _ _ _ _ (f n l) (closed e p q n l)
  · intro x hx y
    have ht := closed e (p+1) q n l ⟨x.val,hx⟩ y
    rw [Nat.succ_add] at ht
    exact ht
  · intro x y hy
    exact closed e p (q+1) n l x ⟨y.val,hy⟩

lemma agreement (u : Multiplication.Symbols U) (v : Multiplication.Symbols T)
    (w : Multiplication.Symbols Q)
    (p q : ℕ) (n l : ℤ)
    (ν : U.piece p n →+ T.piece q l →+ Q.piece (p+q) (n+l))
    (hν : ∀ x y, ν (U.cls p n x) (T.cls q l y) =
      Q.cls (p+q) (n+l) ⟨_,closed e p q n l x y⟩)
    (r : ℕ) (hr : p+q ≤ r) (a : Product U.pages T.pages Q.pages μ r)
    (x : U.piece p n) (y : T.piece q l) :
    a.mul p q n l (p+q : ℕ) (n+l) (by omega) rfl
      (u.symbol p r n (by omega) x) (v.symbol q r l (by omega) y) =
    w.symbol (p+q) r (n+l) hr (ν x y) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨i,j,hi,hj,hk⟩ := e p q n l x y
  obtain ⟨zi,ei⟩ := u.formula p r n (by omega) x i hi
  obtain ⟨zj,ej⟩ := v.formula q r l (by omega) y j hj
  obtain ⟨_,ek⟩ := w.formula (p+q) r (n+l) hr ⟨_,closed e p q n l x y⟩ _ hk
  obtain ⟨_,eq⟩ := a.reps p q n l (p+q : ℕ) (n+l) (by omega) rfl i j zi zj
  erw [hν x y,ei,ej,ek,eq]
end Graded
end

section
def degrees (S : SphereSystem P) : Multiplication.Degrees P :=
  ⟨S.S,S.a,S.universal,S.zero,S.split,S.leftUnit,S.rightUnit,S.assoc⟩

/- It is important here to use the very windows that realize the layer
pairing. A separately chosen system of isomorphisms with cofibers need
not carry the connecting maps or the products to one another. -/
include V in
lemma assemble (S : SphereSystem P) (law : TowerBoundary.TensorBoundary S) :
    Nonempty (Multiplication.Pairing (data A) (data B') (data C) (degrees S) m
      (views A) (views B') (views C)) := by
  let := P.derived
  obtain ⟨μ,rep⟩ := TowerBoundary.represents S V.realized
    (data A).laws (data B').laws (data C).laws smashPairings
  have lifts := TowerBoundary.lifts law rep
  choose pages deriv using productDescent (data A).pages (data B').pages (data C).pages μ lifts
  obtain ⟨g,hg⟩ := completed (data A) (data B') (data C) (quotientMap V) (transition V)
  choose f hf using fun (n l : ℤ) => smashPairings P (S.universal (-n)) (S.universal (-l)) g
    (TowerBoundarySpec.generator S n l)
  have e := detection V S μ rep g hg f hf
  choose ν hν using graded e
  exact ⟨{
    w := V.pair.w
    layerMap := V.pair.q
    «over» := V.pair.over
    left := V.pair.left
    right := V.pair.right
    square := V.pair.square
    first := V.pair.initial
    raw := μ
    onLayers := rep.raw
    pages := pages
    derivation := deriv
    quotient := quotientMap V
    under := under V
    transition := transition V
    completed := g
    restrict := hg
    mul := f
    eval := hf
    closed := closed e
    graded := ν
    filtered := hν
    compatible := fun p q n l r hr =>
      agreement e (views A) (views B') (views C) p q n l (ν p q n l) (hν p q n l) r hr (pages r)
  }⟩
end

end IndexGeometry.TOP05.Tower.Completed

namespace IndexGeometry.TOP05.Tower
open TheoriesSpec AdamsSpec TowerSpec Completed TowerRealization.FilteredSmash
universe u
set_option maxHeartbeats 2000000

theorem multiplicative : TowerSpec.multiplicative.{u} := by
  intro P E R F
  obtain ⟨S,law⟩ := TowerBoundary.tensorSystems P sphereTests
    (fun h x => smashTriangle h x) smashPairings
  let K := fun (X : Ho.{u}) (D : Resolution F X) => (preparedExists D).some
  let A := fun (X : Ho.{u}) (D : Resolution F X) => (systemExists (K X D).K).some
  refine ⟨degrees S,fun X D => data (A X D),fun X D => views (A X D),?_⟩
  intro X Y W D G H m
  obtain ⟨L⟩ := prescribedExists (A X D) (A Y G) (K W H) m leadingPairing
  obtain ⟨V⟩ := windowsExist L (A W H)
  exact Completed.assemble V S law

theorem sphereMultiplication : TowerSpec.sphereMultiplication.{u} := by
  intro P E R
  let := P.derived
  obtain ⟨F,hF,D,_⟩ := unitResolution P R (sphere P)
  obtain ⟨J,A,U,pair⟩ := multiplicative F
  exact ⟨F,hF,D,J,A _ D,U _ D,pair D D D (λ_ (sphere P)).hom⟩


open Couples

theorem powers : TowerSpec.powers.{u} := by
  intro P E R F X Y D G l h p q
  let := P.derived
  let := P.braiding
  have loc (s : ℕ) : IsIso (l ▷ stage F Y s) := by
    induction s with
    | zero => exact h
    | succ s ih => exact localTensor l F.I (stage F Y s) ih
  have hY : IsIso (l ▷ Y) := h
  let B := stage F Y q
  let m := inv (l ▷ Y) ≫ (λ_ Y).hom
  have e : IsIso (l ▷ B) := loc q
  have base : inv (l ▷ B) ≫ (λ_ B).hom ≫ toInput G q = X ◁ toInput G q ≫ m := by
    apply (cancel_epi (l ▷ B)).mp
    unfold m
    erw [IsIso.hom_inv_id_assoc,← whisker_exchange_assoc,IsIso.hom_inv_id_assoc,
      leftUnitor_naturality]; rfl
  change ∃ c : stage F X p ⊗ B ≅ stage F Y (p+q),
    c.hom ≫ toInput G (p+q) = (toInput D p ⊗ₘ toInput G q) ≫ m
  rw [Nat.add_comm p q]
  induction p with
  | zero =>
    refine ⟨(asIso (l ▷ B)).symm ≪≫ λ_ B,?_⟩
    erw [Iso.trans_hom,Iso.symm_hom,asIso_inv,Category.assoc,base,
      show toInput D 0 = 𝟙 X from rfl,id_tensorHom]; rfl
  | succ p ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨(α_ F.I (stage F X p) B) ≪≫ (tensorLeft F.I).mapIso c,?_⟩
    have a := @shiftLeft Ho _ P.derived F.I F.U (stage F X p) B (stage F Y (q+p))
      F.loc F.i (D.localStage p) (G.localStage _) c.hom
    change ((α_ F.I (stage F X p) B).hom ≫ F.I ◁ c.hom) ≫
      step F Y (q+p) (G.localStage _) ≫ toInput G (q+p) =
        ((step F X p (D.localStage _) ≫ toInput D p) ⊗ₘ toInput G q) ≫ m
    erw [← Category.assoc,Category.assoc (α_ F.I (stage F X p) B).hom,a,Category.assoc,hc,
      ← Category.assoc,whiskerRight_comp_tensorHom]
    rfl

theorem localSphereMultiplication : TowerSpec.localSphereMultiplication.{u} := by
  intro P E R F
  let := P.derived
  let := F.idempotent
  obtain ⟨D⟩ := resolution F F.U F.idempotent
  obtain ⟨J,A,U,pair⟩ := multiplicative F
  exact ⟨D,J,A _ D,U _ D,pair D D D (inv (right P F.loc F.U) ≫ (λ_ F.U).hom)⟩

theorem inputProducts : TowerSpec.inputProducts.{u} := by
  intro P E R F X Y W D G H A B C J m U V T M
  let := P.derived
  have compare (p : ℕ) : (A.lim.compare ⊗ₘ B.lim.compare) ≫ M.completed ≫ C.res p =
      m ≫ C.lim.compare ≫ C.res p := by
    erw [M.restrict,← Category.assoc,tensorHom_comp_tensorHom,
      A.lim.compatible,B.lim.compatible,C.lim.compatible,M.under]
  refine ⟨compare,?_,?_⟩
  · intro sep n l f g
    erw [M.eval]
    apply sub_eq_zero.mp
    apply sep
    intro s
    change (homotopy (-(n+l))).map (C.res s) _ = 0
    erw [map_sub,← TowerBoundary.evalComp _ _ (C.res s) _,← TowerBoundary.evalComp _ _ (C.res s) _,
      Category.assoc,← tensorHom_comp_tensorHom,Category.assoc,compare s,
      Category.assoc,Category.assoc,sub_self]
  · intro p q r hr w hw n l f g
    let a := (homotopy (-n)).map f (J.a _)
    let b := (homotopy (-l)).map g (J.a _)
    let z := J.test n l
    let v := M.w p q
    let R₁ := (homotopy (-(n+l))).map ((f ⊗ₘ g) ≫ v) z
    let R₂ := (homotopy (-(n+l))).map ((f ⊗ₘ g) ≫ w) z
    have lift :
        M.raw p q n l (p+q : ℕ) (n+l) (by omega) rfl (j A.cpl p n a) (j B.cpl q l b) =
          j C.cpl (p+q : ℕ) (n+l) R₁ := by
      have e := M.onLayers p q n l (f ≫ insert P R _) (g ≫ insert P R _)
      erw [← tensorHom_comp_tensorHom,Category.assoc,M.square,← Category.assoc _ (M.w p q),
        TowerBoundary.evalComp _ f,TowerBoundary.evalComp _ g,
        TowerBoundary.evalComp _ _ (insert P R (stage F W (p+q)))] at e
      exact e
    have eq : (homotopy (-(n+l))).map (toInput H (p+q)) R₁ =
        (homotopy (-(n+l))).map (toInput H (p+q)) R₂ := by
      unfold R₁ R₂ v
      erw [← TowerBoundary.evalComp _ _ _ z,← TowerBoundary.evalComp _ ((f ⊗ₘ g) ≫ w) _ z,
        Category.assoc,M.over,Category.assoc _ w,hw]
      rfl
    obtain ⟨_,e⟩ := (M.pages r).reps p q n l (p+q : ℕ) (n+l) (by omega) rfl _ _
      (Bj (C := A.cpl) (p := p) (n := n) a) (Bj (C := B.cpl) (p := q) (n := l) b)
    refine ⟨Bj _,Bj _,Bj _,e.trans ?_⟩
    erw [Page.eq,lift,← map_sub,Symbols.stable C.laws (by omega),map_sub]
    have eq' : Symbols.f C.laws (p+q : ℕ) (n+l) R₁ = Symbols.f C.laws (p+q : ℕ) (n+l) R₂ := eq
    erw [eq',sub_self]
    exact AddSubgroup.zero_mem _
end IndexGeometry.TOP05.Tower

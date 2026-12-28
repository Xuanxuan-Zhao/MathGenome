import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HConnectedHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_4
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.UniversalCoefficientsHomology P202Specs.CohomologyPairs
open P202Specs.Topology P202Specs.RelativeFundamentalClass Function
universe u v
namespace JointTopology.Homotopy.HConnectedHomology
open HRel.Spec C1_4.Spec HPi.Spec HDiskClass.Spec

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private abbrev piMap (f : C(X,Y)) (r : ℕ) (x : X) :=
  higherInduced r (⟨f,rfl⟩ : PointedMap X Y x (f x))

private lemma connected (A : Set X) (n : ℕ) (a : A)
    (p : ∀ x y : A, Joined x y) (q : ∀ x y : X, Joined x y)
    (sur : ∀ r, r ≤ n → ∀ x : A, Surjective (higherInduced r (incl x)))
    (inj : ∀ r, r < n → ∀ x : A, Injective (higherInduced r (incl x))) :
    relativeConnected (n+1) A := by
  refine ⟨fun z => ⟨a,q _ _⟩, ?_⟩
  intro r hr x
  have trivial (b : relativePi r A x) : b = constantClass r A x := by
    have hb : b ∈ Set.range (C1_2.inc r A x) := by
      cases r with
      | zero =>
        apply (HPairLow.exact_relative _ C1_2.incFormula b).mpr
        obtain ⟨y,hy⟩ := ZerothHomotopy.mk_surjective (endpoint b)
        rw [← hy]
        exact ZerothHomotopy.sound (p y x).some
      | succ r =>
        apply ((C1_4.exactGroups X A x r).2.2 _ C1_2.incFormula b).mpr
        apply inj r (by omega) x
        rw [map_one]
        exact (C1_4.atSubspace _).mp ⟨b,rfl⟩
    obtain ⟨z,rfl⟩ := hb
    exact ((C1_4.exactGroups X A x r).2.1 _ C1_2.incFormula z).mp (sur r (by omega) x z)
  exact ⟨fun b c => (trivial b).trans (trivial c).symm⟩

/-- A contraction in a single degree uses exactness only up to that degree.
At the induction step the previous lift makes the residual map land in cycles. -/
private lemma contract (K : ChainComplex (ModuleCat.{u} ℤ) ℕ)
    [∀ j, Projective (K.X j)] (i : ℕ) (h : ∀ j, j ≤ i → K.ExactAt j) :
    ∃ (r : K.X i ⟶ K.X (i+1)) (s : K.X (i-1) ⟶ K.X i),
      r ≫ K.d (i+1) i + K.d i (i-1) ≫ s = 𝟙 _ := by
  induction i with
  | zero =>
    have e := (exactAt_iff' K 1 0 0 (by simp) (by simp)).mp (h 0 le_rfl)
    refine ⟨e.liftFromProjective (𝟙 _) (by simp), 0, ?_⟩
    simp only [comp_zero, add_zero]
    exact e.liftFromProjective_comp _ _
  | succ i ih =>
    obtain ⟨r,s,eq⟩ := ih (fun j hj => h j (by omega))
    have e := (exactAt_iff' K (i+2) (i+1) i (by simp) (by simp)).mp (h _ le_rfl)
    have z : (𝟙 _ - K.d (i+1) i ≫ r) ≫ K.d (i+1) i = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, eq_sub_iff_add_eq.mpr eq,
        Preadditive.comp_sub, Category.comp_id, ← Category.assoc, d_comp_d, zero_comp, sub_zero,
        sub_self]
    refine ⟨e.liftFromProjective _ z, r, ?_⟩
    exact eq_add_of_sub_eq (e.liftFromProjective_comp _ z).symm |>.symm

/-- Transfer the relative Hurewicz vanishing to nonnegative chains.
At zero the outgoing differential of the integer complex has zero target. -/
private lemma exactNat (P : Pair.{u}) (i : ℕ)
    (h : Subsingleton (relativeHomology ℤ ℤ P i)) :
    (nonnegative ℤ ℤ P).ExactAt i := by
  let L := ordinary ℤ ℤ P
  let K := nonnegative ℤ ℤ P
  let e := ordinaryDegreeIso ℤ ℤ P
  have d (j : ℕ) : (e (j+1)).hom ≫ K.d (j+1) j =
      L.d ((j+1 : ℕ) : ℤ) j ≫ (e j).hom := by
    apply (cancel_epi (e (j+1)).inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact (P202.RelativeSingularChains.ordinary_boundary ℤ ℤ P j).symm
  have ex : L.ExactAt i := (exactAt_iff_isZero_homology _ _).mpr
    (ModuleCat.isZero_iff_subsingleton.mpr h)
  rw [exactAt_iff' _ ((i+1 : ℕ) : ℤ) i ((i : ℤ)-1) (by simp) (by simp)] at ex
  rw [exactAt_iff' _ (i+1) i (i-1) (by simp) (by cases i <;> simp)]
  cases i with
  | zero =>
    have z : IsZero (L.X ((0 : ℤ)-1)) :=
      (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P _ (by decide)).1
    let m : L.sc' 1 0 (-1) ⟶ K.sc' 1 0 0 :=
      ⟨(e 1).hom,(e 0).hom,0,d 0,by
        change _ ≫ K.d 0 0 = _ ≫ 0
        rw [K.shape 0 0 (by simp),comp_zero,comp_zero]⟩
    have : Mono m.τ₃ := z.mono _
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono m).mp ex
  | succ i =>
    rw [show (↑(i+1 : ℕ) : ℤ)-1 = i by omega] at ex
    let m : L.sc' ((i+2 : ℕ) : ℤ) (↑(i+1 : ℕ)) i ⟶ K.sc' (i+2) (i+1) i :=
      ⟨(e (i+2)).hom,(e (i+1)).hom,(e i).hom,d (i+1),d i⟩
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono m).mp ex

private lemma splitExact {S : ShortComplex (ModuleCat.{u} ℤ)}
    (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂)
    (h : r ≫ S.f + S.g ≫ s = 𝟙 _) : S.Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  refine ⟨r x, ?_⟩
  have H := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x
  change S.f (r x) + s (S.g x) = x at H
  rwa [hx,map_zero,add_zero] at H

private lemma transport {C : Type*} [Category* C] [Preadditive C]
    (F : C ⥤ ModuleCat.{u} ℤ) [F.Additive] {X Y Z : C}
    {a : X ⟶ Y} {b : Y ⟶ X} {c : X ⟶ Z} {d : Z ⟶ X}
    (h : a ≫ b + c ≫ d = 𝟙 _) :
    F.map a ≫ F.map b + F.map c ≫ F.map d = 𝟙 _ := by
  rw [← F.map_comp, ← F.map_comp, ← F.map_add, h, F.map_id]

private lemma mapped (K : ChainComplex (ModuleCat.{u} ℤ) ℕ)
    [∀ j, Projective (K.X j)] (i : ℕ) (h : ∀ j, j ≤ i → K.ExactAt j)
    (A : Type v) [AddCommGroup A] :
    (((tensorFunctor ℤ A).mapHomologicalComplex _).obj K).ExactAt i ∧
    ((dualComplexFunctor ℤ A (.down ℕ)).obj (.op K)).ExactAt i := by
  obtain ⟨r,s,eq⟩ := contract K i h
  constructor
  · rw [exactAt_iff' _ (i+1) i (i-1) (by simp) (by cases i <;> simp)]
    apply splitExact ((tensorFunctor ℤ A).map r) ((tensorFunctor ℤ A).map s)
    exact transport (tensorFunctor ℤ A) eq
  · rw [exactAt_iff' _ (i-1) i (i+1)
      (by change (ComplexShape.up ℕ).prev i = _; cases i <;> simp)
      (by change (ComplexShape.up ℕ).next i = _; simp)]
    apply splitExact ((dualFunctor ℤ A).map s.op) ((dualFunctor ℤ A).map r.op)
    apply Eq.trans (add_comm _ _)
    have e := congrArg Quiver.Hom.op eq
    rw [op_add, op_comp, op_comp, op_id] at e
    exact transport (dualFunctor ℤ A) e

local notation "Kℤ" => chainFunctor ℤ ℤ

private lemma relativeProjective (P : Pair.{u}) (i : ℕ) : Projective ((nonnegative ℤ ℤ P).X i) := by
  obtain ⟨b,_⟩ := P202.RelativeSingularChains.quotient_basis ℤ P i
  exact ModuleCat.projective_of_free b

/-- The relative groups vanish in degrees i and i+1 after both coefficient
changes. The degreewise splittings give the two short exact sequences. -/
private lemma pairIso (P : Pair.{u}) (i : ℕ)
    (h : ∀ j, j ≤ i+1 → Subsingleton (relativeHomology ℤ ℤ P j))
    (A : Type v) [AddCommGroup A] :
    let F := inclusion Kℤ P
    IsIso (homologyMap (((tensorFunctor ℤ A).mapHomologicalComplex _).map F) i) ∧
    IsIso (homologyMap ((dualComplexFunctor ℤ A (.down ℕ)).map F.op) i) := by
  let := relativeProjective P
  have ha := mapped (nonnegative ℤ ℤ P) i (fun j hj => exactNat P j (h j (by omega))) A
  have hb := mapped (nonnegative ℤ ℤ P) (i+1) (fun j hj => exactNat P j (h j hj)) A
  let S := sequence Kℤ P
  have hs := P202.RelativeSingularChains.sequence_shortExact Kℤ P
  let σ (j : ℕ) :=
    @ShortComplex.ShortExact.splittingOfProjective _ _ _ _ (hs j) (relativeProjective P j) inferInstance
  constructor
  · have he : (S.map ((tensorFunctor ℤ A).mapHomologicalComplex _)).ShortExact :=
      (shortExact_iff_degreewise_shortExact _).mpr fun j =>
        ((σ j).map (tensorFunctor ℤ A)).shortExact
    have hm := (he.homology_exact₁ (i+1) i rfl).mono_g (hb.1.isZero_homology.eq_of_src _ _)
    have hp := (he.homology_exact₂ i).epi_f (ha.1.isZero_homology.eq_of_tgt _ _)
    exact @isIso_of_mono_of_epi _ _ _ _ _ _ hm hp
  · have he : (S.op.map (dualComplexFunctor ℤ A (.down ℕ))).ShortExact :=
      (shortExact_iff_degreewise_shortExact _).mpr fun j =>
        ((σ j).op.map (dualFunctor ℤ A)).shortExact
    have hm := (he.homology_exact₂ i).mono_g (ha.2.isZero_homology.eq_of_src _ _)
    have hp := (he.homology_exact₃ i (i+1) rfl).epi_f (hb.2.isZero_homology.eq_of_tgt _ _)
    exact @isIso_of_mono_of_epi _ _ _ _ _ _ hm hp

private lemma piComp (f : C(X,Y)) (g : C(Y,Z)) (r : ℕ) (x : X) :
    ⇑(piMap (g.comp f) r x) = piMap g r (f x) ∘ piMap f r x :=
  congrArg DFunLike.coe (P202.Topology.higherInduced_comp r
    (⟨f,rfl⟩ : PointedMap X Y x (f x)) (⟨g,rfl⟩ : PointedMap Y Z (f x) (g (f x))))

private lemma relativeVanishing (hu : C2_8.Spec.hurewicz.{u}) [HCG.Spec.Generated Z]
    (B : Set Z) (e : X ≃ₜ B) (p : C(Z,Y)) (hp : weakEquivalence p)
    (n : ℕ) (x : X) (cx : ∀ a b : X, Joined a b) (cy : ∀ a b : Y, Joined a b)
    (sx : ∀ a : X, Subsingleton (positivePi 0 X a))
    (ty : ∀ r : ℕ, n < r+1 → ∀ y : Y, Subsingleton (positivePi r Y y))
    (iso : ∀ r : ℕ, r+1 ≤ n → ∀ a : X,
      Bijective (piMap (p.comp ((⟨Subtype.val,continuous_subtype_val⟩ : C(B,Z)).comp
        ⟨e,e.continuous⟩)) r a)) :
    ∀ i : ℕ, i ≤ n+1 → Subsingleton (relativeHomology ℤ ℤ (boundaryPair Z B) i) := by
  let g : C(X,B) := ⟨e,e.continuous⟩
  let j : C(B,Z) := ⟨Subtype.val,continuous_subtype_val⟩
  have he : weakEquivalence g := P202.Topology.homeomorph_weakHomotopyEquivalence e
  have cb (a b : B) : Joined a b := by
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact (cx a b).map e.continuous
  have cz (a b : Z) : Joined a b := by
    have h : ZerothHomotopy.mk a = ZerothHomotopy.mk b :=
      hp.1.1 (ZerothHomotopy.sound (cy (p a) (p b)).some)
    exact Quotient.exact h
  have sb (a : B) : Subsingleton (positivePi 0 B a) := by
    obtain ⟨b,rfl⟩ := e.surjective a
    have := sx b
    exact (he.2 0 b).2.subsingleton
  have bij (r : ℕ) (hr : r < n) (a : B) : Bijective (higherInduced r (incl a)) := by
    obtain ⟨b,rfl⟩ := e.surjective a
    have h : Bijective (piMap (p.comp (j.comp g)) r b) := iso r hr b
    rw [piComp,piComp] at h
    have h' := ((hp.2 r (j (g b))).of_comp_iff' _).mp h
    exact ((he.2 r b).of_comp_iff _).mp h'
  -- In degree n+1 the target group is trivial by truncation.
  have sur (r : ℕ) (hr : r ≤ n) (a : B) : Surjective (higherInduced r (incl a)) := by
    by_cases h : r < n
    · exact (bij r h a).2
    intro z
    exact ⟨1,(hp.2 r a.val).1 ((ty r (by omega) _).elim _ _)⟩
  have hc := connected B n (e x) cb cz sur (fun r hr a => (bij r hr a).1)
  obtain ⟨_,h,_,_,_,_,_,_,_,_,rel,_,_⟩ := hu
  exact fun i hi => (rel n Z B (e x) cb sb hc).2 i (by omega)

private def Good {U V : TopCat.{u}} (f : U ⟶ V) (A : Type v) [AddCommGroup A] (i : ℕ) :=
  IsIso (homologyMap (((tensorFunctor ℤ A).mapHomologicalComplex _).map ((Kℤ).map f)) i) ∧
  IsIso (homologyMap ((dualComplexFunctor ℤ A (.down ℕ)).map ((Kℤ).map f).op) i)

private lemma goodComp {U V W : TopCat.{u}} {f : U ⟶ V} {g : V ⟶ W}
    {A : Type v} [AddCommGroup A] {i : ℕ} (hf : Good f A i) (hg : Good g A i) :
    Good (f ≫ g) A i := by
  obtain ⟨hf₁,hf₂⟩ := hf
  obtain ⟨hg₁,hg₂⟩ := hg
  unfold Good
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, homologyMap_comp,
    op_comp, CategoryTheory.Functor.map_comp, homologyMap_comp]
  constructor <;> infer_instance

private lemma factorComparison (hu : C2_8.Spec.hurewicz.{u})
    (hw : C2_4.Spec.weakHomology.{u,v}) [HCG.Spec.Generated Z] [HCG.Spec.Generated Y]
    (B : Set Z) (e : X ≃ₜ B) (p : C(Z,Y)) (hp : weakEquivalence p)
    (n : ℕ) (x : X) (cx : ∀ a b : X, Joined a b) (cy : ∀ a b : Y, Joined a b)
    (sx : ∀ a : X, Subsingleton (positivePi 0 X a))
    (ty : ∀ r : ℕ, n < r+1 → ∀ y : Y, Subsingleton (positivePi r Y y))
    (iso : ∀ r : ℕ, r+1 ≤ n → ∀ a : X,
      Bijective (piMap (p.comp ((⟨Subtype.val,continuous_subtype_val⟩ : C(B,Z)).comp
        ⟨e,e.continuous⟩)) r a))
    (A : Type v) [AddCommGroup A] (i : ℕ) (hi : i ≤ n) :
    Good ((TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of B) e).hom ≫
      (boundaryPair Z B).inclusion ≫ TopCat.ofHom p) A i := by
  have van := relativeVanishing hu B e p hp n x cx cy sx ty iso
  apply goodComp
  · unfold Good
    constructor <;> infer_instance
  · apply goodComp
    · exact pairIso (boundaryPair Z B) i (fun j hj => van j (by omega)) A
    · exact (hw p hp).2 A i

open HReplacements.Spec
open private proj embedding from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
open private projWeak from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWStep

theorem comparison : Spec.comparison.{u,v} := by
  intro X Y _ _ _ _ f n _ hx cx cy sx _ ty iso F A _ i hi
  obtain ⟨x⟩ := hx
  obtain ⟨⟨gen,_,_⟩,_⟩ := HCylinder.factor.{u,u} f
  let p : C(cylinder f,Y) := ⟨_,proj f⟩
  let e := (embedding f).toHomeomorph
  exact factorComparison C2_8.hurewicz C2_4.weakHomology (Set.range (cylinderIn f))
    e p (projWeak f) n x cx cy sx ty iso A i hi

end JointTopology.Homotopy.HConnectedHomology

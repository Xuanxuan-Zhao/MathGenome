import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnCoefficients
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnStages
noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence
open TriangleSpec JamesPowerOperationsSpec TheoriesSpec ModOperationsSpec MonoidalCategory
open Exactness Bar
set_option maxHeartbeats 1200000

section
variable {C : Type*} [Category* C] [Preadditive C] (F : C ⥤ AddCommGrpCat.{0})
  [F.Additive] {D X : C} {J : Type} [Fintype J]

def applyAt (x : F.obj D) : (D ⟶ X) →+ F.obj X where
  toFun f := F.map f x
  map_zero' := by rw [F.map_zero]; rfl
  map_add' f g := by rw [F.map_add]; rfl

lemma splitCoordinates [DecidableEq J] (i : J → (D ⟶ X)) (h : IsColimit (Cofan.mk _ i))
    {p : ℕ} (c : F.obj D ≃+ ZMod p) :
    ∃ e : F.obj X ≃+ (J → ZMod p), ∀ v x w,
      e (F.map (i v) x) w = (if w = v then c x else 0) := by
  classical
  let b := Bicone.ofColimitCocone h
  have tot : ∑ j, b.π j ≫ i j = 𝟙 X :=
    IsBilimit.total (biconeIsBilimitOfColimitCoconeOfIsColimit h)
  let q : F.obj X →+ (J → ZMod p) :=
    { toFun := fun x j => c (F.map (b.π j) x)
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }
  have test (v : J) (x : F.obj D) (w : J) :
      q (F.map (i v) x) w = (if w = v then c x else 0) := by
    change c (F.map (b.π w) (F.map (b.ι v) x)) = _
    rw [← ConcreteCategory.comp_apply,← F.map_comp]
    by_cases a : w = v
    · subst w; rw [bicone_ι_π_self,F.map_id,ite_eq_left rfl]; rfl
    · rw [bicone_ι_π_ne b (Ne.symm a),F.map_zero,ite_eq_right a]
      exact c.map_zero
  refine ⟨AddEquiv.ofBijective q ⟨?_,?_⟩,test⟩
  · intro x y e
    have expansion (z : F.obj X) : z = ∑ j, F.map (i j) (F.map (b.π j) z) := by
      have a := congrArg (applyAt F (X := X) z) tot
      rw [map_sum] at a
      simp only [applyAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,F.map_comp,
        ConcreteCategory.comp_apply,F.map_id,ConcreteCategory.id_apply] at a
      exact a.symm
    rw [expansion x,expansion y]
    exact Finset.sum_congr rfl fun j _ => congrArg (F.map (i j)) (c.injective (congrFun e j))
  · intro y
    refine ⟨∑ j, F.map (i j) (c.symm (y j)),?_⟩
    funext w
    rw [map_sum,Finset.sum_apply]
    simp [test]
end

lemma reduceAux {p : ℕ} [Fact p.Prime] (f : Word → ℤ) (w : Word) :
    (aux f w : ZMod p) = δ (fun u => (f u : ZMod p)) w := by
  induction w generalizing f with
  | nil => simp [aux,δ]
  | cons a l ih =>
    cases l with
    | nil => simp [aux,δ]
    | cons b t =>
      rw [aux,face,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ih]
      rfl

variable (P : Presentation.{0}) (R : ConvenientSpectrum.{0}) (s n : ℕ)

lemma additiveValue [Preadditive stableCategory.{0}] (d : ℕ) :
    (value P R s n d).Additive := by
  let := RightBasis.coproducts.{0}
  let : HasFiniteCoproducts stableCategory.{0} := hasFiniteCoproducts_of_hasCoproducts _
  let : HasBinaryBiproducts stableCategory.{0} := HasBinaryBiproducts.of_hasBinaryCoproducts
  let F := theory P R s
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let := Functor.additive_of_preservesBinaryBiproducts F
  let j := degreeAt n s d
  let Q := Triangles.P.{0} j
  have : Q.Additive := by
    obtain ⟨x,hx⟩ := Triangles.repAll.{0} j
    constructor
    intro X Y f g
    ext y
    obtain ⟨a,rfl⟩ := (hx X).2 y
    change Q.map (f+g) (Q.map a x) = Q.map f (Q.map a x) + Q.map g (Q.map a x)
    simp only [← ConcreteCategory.comp_apply,← Q.map_comp,Preadditive.comp_add]
    exact Triangles.addEval Q _ x hx _ _ _
  exact inferInstanceAs (F ⋙ Q).Additive

open CategoryTheory.Functor
open JointGeometry.StableModels.SuspensionGeometry.Specs

def stableSigma (j k : ℤ) (h : j+1 = k) :
    G (theory P R s) j ≅ T.functor ⋙ G (theory P R s) k :=
  let a : theory P R s ⋙ shiftF ≅ shiftF ⋙ theory P R s :=
    isoWhiskerLeft (U s).inverse (smashShift P R) ≪≫
      isoWhiskerRight (commute s) (smashF P R)
  isoWhiskerLeft (theory P R s) (piShift j) ≪≫
    isoWhiskerRight a (Triangles.P (j+1)) ≪≫ eqToIso (by rw [h]; rfl)

lemma sigmaFactor (j k : ℤ) (h : j+1 = k) (X : ConvenientSpectrum.{0}) :
    ((sigma P R s j ≪≫ eqToIso (by rw [h])) :
      L ⋙ G (theory P R s) j ≅ suspensionFunctor ⋙ L ⋙ G (theory P R s) k).inv.app X =
      (G (theory P R s) k).map (shiftIso.app X).hom ≫
        (stableSigma P R s j k h).inv.app (L.obj X) := by
  subst k
  simp only [sigma,stableSigma,eqToIso_refl,Iso.trans_refl]
  rfl

def lower (d : ℕ) : value P R s n (d+1) ≅ T.functor ⋙ value P R s n d :=
  stableSigma P R s _ _ (by unfold degreeAt; omega)

lemma differential_eq (d : ℕ) (x : K P R s n d d) :
    differential P R s n d x =
      (lower P R s n d).inv.app (V n (d+1)) ((value P R s n d).map (attaching n d) x) := by
  let F := value P R s n d
  let Q := value P R s n (d+1)
  let u := L.map (convenientBoundary (arrow n d))
  let v := L.map (convenientCofiberInclusion (arrow n (d+1)))
  let a := (shiftIso.app (A n (d+1))).hom
  let e := lower P R s n d
  change ((F.map u ≫ (shiftAt P R s n d).inv.app _) ≫ Q.map v) x =
    (F.map (u ≫ a ≫ T.functor.map v) ≫ e.inv.app _) x
  have fac : (shiftAt P R s n d).inv.app (A n (d+1)) =
      F.map a ≫ e.inv.app _ := sigmaFactor P R s _ _ (by unfold degreeAt; omega) _
  have nat : F.map (T.functor.map v) ≫ e.inv.app _ = e.inv.app _ ≫ Q.map v :=
    e.inv.naturality v
  erw [fac,F.map_comp u,F.map_comp a (T.functor.map v),
    Category.assoc (F.map u),Category.assoc (F.map a),
    Category.assoc (F.map u),Category.assoc (F.map a),nat]

abbrev line (d : ℕ) := (value P R s n d).obj (cellSphere n d)

variable {p : ℕ} [Fact p.Prime]
section
variable [Preadditive Ho.{0}] (S : ℤ → Ho.{0})
  (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
  (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))

def initialCoord :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
      line P R s n 0 ≃+ ZMod p := by
  let := P.derived
  let := P.braiding
  intro _ dual
  let j := degreeAt n s 0
  let E := underlying P R
  let Y := (U s).inverse.obj (cellSphere n 0)
  let a : Y ≅ Connectivity.D j :=
    (U s).inverse.mapIso (shiftSphere j s ≪≫ eqToIso (by
      unfold cellSphere j degreeAt
      rw [sub_add_cancel])).symm ≪≫ ((U s).unitIso.app _).symm
  let b := (ModOperations.Coefficients.identifySphere P S π nat j).some
  let z : E ⊗ P.comparison.functor.obj Y ≅ S j ⊗ E :=
    (tensorLeft E).mapIso (P.comparison.functor.mapIso a ≪≫ b) ≪≫ β_ E _
  exact (evaluated P R s n S π 0 _).trans ((homPost (S j) z).trans
    ((dual.2 j).choose.trans AddEquiv.ulift))
end

variable (t : ∀ d, cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)))

include t in
def advanceLine (d : ℕ) : line P R s n d ≅ line P R s n (d+1) :=
  (value P R s n d).mapIso (t d) ≪≫ (lower P R s n d).symm.app _

include t in
def coord (c : line P R s n 0 ≃+ ZMod p) : ∀ d, line P R s n d ≃+ ZMod p
  | 0 => c
  | d+1 => (advanceLine P R s n t d).addCommGroupIsoToAddEquiv.symm.trans (coord c d)

lemma transportEntry (d : ℕ) (v : cellSphere n d ⟶ V n d)
    (i : WordsAt n (d+1) → (cellSphere n (d+1) ⟶ V n (d+1)))
    [Fintype (WordsAt n (d+1))] (m : WordsAt n (d+1) → ℤ)
    (h : letI := Triangles.additive.{0}.choose
         v ≫ attaching n d = ∑ w, m w • ((t d).hom ≫ T.functor.map (i w)))
    (x : line P R s n d) :
    differential P R s n d ((value P R s n d).map v x) =
      ∑ w, m w • (value P R s n (d+1)).map (i w) ((advanceLine P R s n t d).hom x) := by
  let := Triangles.additive.{0}.choose
  let F := value P R s n d
  let Q := value P R s n (d+1)
  let e := lower P R s n d
  let : F.Additive := additiveValue P R s n d
  let a := applyAt F (X := T.functor.obj (V n (d+1))) x
  rw [differential_eq]
  change e.inv.app _ ((F.map v ≫ F.map (attaching n d)) x) = _
  rw [← F.map_comp]
  change (e.inv.app _).hom (a (v ≫ attaching n d)) = _
  rw [h,_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [_root_.map_zsmul,_root_.map_zsmul]
  have nat : F.map (T.functor.map (i w)) ≫ e.inv.app _ = e.inv.app _ ≫ Q.map (i w) :=
    e.inv.naturality (i w)
  change m w • ((F.map ((t d).hom ≫ T.functor.map (i w)) ≫ e.inv.app _) x) = _
  erw [F.map_comp (t d).hom,Category.assoc (F.map (t d).hom),nat]
  rfl

lemma reduceMult (v w : Word) : (mult v w : ZMod p) = shuffleCoboundary (spike p v) w := by
  rw [shuffle_formula,mult,reduceAux]
  simp [apply_ite Int.cast]
  rfl

lemma incidenceFromStable (c : line P R s n 0 ≃+ ZMod p) (h : StableIncidence n) :
    ∃ e, Incidence (p := p) P R s n e := by
  classical
  let := Triangles.additive.{0}.choose
  let (d : ℕ) : Finite (WordsAt n d) := finite_words n d
  let (d : ℕ) : Fintype (WordsAt n d) := Fintype.ofFinite _
  obtain ⟨i,hi,t,ht⟩ := h
  let (d : ℕ) : (value P R s n d).Additive := additiveValue P R s n d
  let b := coord P R s n t c
  choose e he using fun d =>
    splitCoordinates (value P R s n d) (i d) (hi d).some (b d)
  refine ⟨e,incidence_of_entries P R s n e ?_⟩
  intro d v w
  let x := (b d).symm 1
  have hx : b d x = 1 := (b d).apply_symm_apply _
  have hy : b (d+1) ((advanceLine P R s n t d).hom x) = 1 := by
    change b d ((advanceLine P R s n t d).addCommGroupIsoToAddEquiv.symm
      ((advanceLine P R s n t d).addCommGroupIsoToAddEquiv x)) = 1
    rw [AddEquiv.symm_apply_apply,hx]
  have test : (e d).symm (fun u => spike p v.val u.val) =
      (value P R s n d).map (i d v) x := by
    apply (e d).injective
    rw [AddEquiv.apply_symm_apply]
    funext u
    rw [he,hx]
    simp only [spike,Subtype.val_inj]
  change e (d+1) (differential P R s n d ((e d).symm (fun u => spike p v.val u.val))) w = _
  rw [test,transportEntry P R s n t d (i d v) (i (d+1)) (fun u => mult v.val u.val)
    (ht d (word_bound w) v) x,_root_.map_sum,Finset.sum_apply]
  simp only [_root_.map_zsmul,Pi.smul_apply,he,hy]
  rw [Finset.sum_eq_single w]
  · simp [zsmul_eq_mul,reduceMult]
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

theorem comparison_of_stableIncidence : JamesColumnCoefficientsSpec.result := by
  intro p hp P pre
  let := P.derived
  let := P.braiding
  intro hF E M comm S π u m a nat prod dual pres i hi stable h
  let R := OrthogonalSpec.restrict (EMSpec.HSp hF)
  let c := initialCoord P R (i*(p*2-2)) (p*i) S π nat dual
  exact comparison_of_incidence P R S π nat hi h dual
    (incidenceFromStable P R _ _ c stable)

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerColumns.Cells.Sequence

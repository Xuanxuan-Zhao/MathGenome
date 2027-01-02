import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.AdamsCompletion
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.GroupTheory.FiniteAbelian.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.FiniteGeneration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Tower
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.AdamsCompletion
open TheoriesSpec AdamsSpec TowerSpec FiniteGenerationSpec StableConesSpec AdamsCompletionSpec
open FiniteGeneration
universe u
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {P : Presentation.{u}} {X : Ho.{u}} {p : Nat.Primes}

def Below (A : stableCategory.{u}) : Prop :=
  ∃ b : ℤ, ∀ j : ℤ, j < b → Subsingleton ((groups j).obj A)

lemma cellBelow {A : stableCategory.{u}} (h : CompactSpec.Cell A) : Below A := by
  induction h with
  | zero h => exact ⟨0, fun j _ => zeroGroups h j⟩
  | sphere h =>
    obtain ⟨S,d,hs,e⟩ := h
    exact ⟨d, fun _ hj => negative hj ⟨S,hs,e⟩⟩
  | iso _ i ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b, fun j hj => by
      have := hb j hj
      exact ((groups j).mapIso i).addCommGroupIsoToAddEquiv.surjective.subsingleton⟩
  | attach f hs _ ih =>
    obtain ⟨S,d,hS,e⟩ := hs
    obtain ⟨b,hb⟩ := ih
    refine ⟨min b (d+1),fun j hj => ?_⟩
    letI := hb j (by omega)
    exact (layerSurj (.cell f (d := d+1) (by rw [add_sub_cancel_right]; exact ⟨S,hS,e⟩))
      j (by omega)).subsingleton

lemma modelBelow {A : stableCategory.{u}} {b : ℤ} (h : Model b A) : Below A := by
  obtain ⟨D,c,rfl,hz,hl,hc⟩ := h
  refine ⟨b,fun j hj => ?_⟩
  have hs (n : ℕ) : Subsingleton ((groups j).obj (D.obj n)) := by
    induction n with
    | zero => exact zeroGroups hz j
    | succ n ih => exact (layerSurj (hl n) j (by omega)).subsingleton
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u} _
  apply subsingleton_of_forall_eq (0 : (groups j).obj c.pt)
  intro x
  obtain ⟨n,_,y,hy⟩ := Concrete.exists_hom_ι_eq_of_isColimit (D ⋙ groups j) (hc j).some x 0
  rw [← hy, (hs n).elim y 0, map_zero]

lemma bounds (h : Input P X) : Bounds P X := by
  obtain ⟨A,ha,hr⟩ := h
  constructor
  · rcases ha with h|⟨b,h⟩
    · exact FiniteGeneration.finite _ _ h hr
    · exact finiteType b _ _ h hr
  have ha' : Below A := ha.elim cellBelow (fun ⟨_,h⟩ => modelBelow h)
  obtain ⟨b,hb⟩ := ha'
  obtain ⟨i,r,e⟩ := hr
  refine ⟨b,fun j hj => ?_⟩
  letI := hb j hj
  have hi : Function.Injective ((groups j).map i) := by
    apply Function.LeftInverse.injective (g := (groups j).map r)
    intro x
    change ((groups j).map i ≫ (groups j).map r) x = x
    rw [← Functor.map_comp,e,(groups j).map_id]
    rfl
  exact hi.subsingleton

open HomotopicalAlgebra OrthogonalComparison OrthogonalSpec ConvolutionSpec

open Functor in
lemma representative (P : Presentation.{u}) (X : Ho.{u}) [Preadditive Ho.{u}] (p : ℕ) :
    ∃ V : ConvenientSpectrum.{u}, Nonempty (X ≅ (seq P).obj V) ∧
      ∃ f : V ⟶ V, (seq P).map f = p • 𝟙 _ := by
  letI := P.model
  haveI : orthQ.{u}.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  obtain ⟨A,ha,⟨a⟩⟩ := TowerRealization.FilteredSmash.cofRepresentative P X
  obtain ⟨V,hv,i,hi,hw⟩ := FibrantObject.HoCat.exists_resolution A
  haveI : IsCofibrant A := ha
  haveI : IsCofibrant V := isCofibrant_of_cofibration i
  haveI := Localization.inverts orthQ _ i ((weakEquivalence_iff _).mp hw)
  let r : restriction ⋙ seq P ≅ orthQ :=
    isoWhiskerRight P.restricts.some.symm P.comparison.functor ≪≫
    isoWhiskerLeft orthQ P.comparison.counitIso ≪≫ orthQ.rightUnitor
  obtain ⟨m,hm⟩ := map_surjective_of_isLocalization orthQ V V (p • 𝟙 _)
  refine ⟨restriction.obj V,⟨a.symm ≪≫ asIso (orthQ.map i) ≪≫ (r.app V).symm⟩,
    restriction.map m,?_⟩
  apply (cancel_mono (r.hom.app V)).mp
  change (restriction ⋙ seq P).map m ≫ _ = _
  rw [r.hom.naturality, hm, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
    Category.id_comp, Category.comp_id]

open JointGeometry.StableExcision.Specs
lemma moore (P : Presentation.{u}) (p : Nat.Primes) (X : Ho.{u}) :
    Nonempty (Moore P p X) := by
  letI := Triangles.additive.{u}.choose
  letI : Preadditive Ho.{u} := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
  obtain ⟨V,⟨e⟩,f,hf⟩ := representative P X p.val
  have h (k : ℕ) : (power f (k+1)).hom ≫ 𝟙 V.obj = f.hom ≫ (power f k).hom :=
    congrArg (fun g : V ⟶ V => g.hom) (Category.comp_id (power f (k+1)))
  haveI (k : ℕ) := StableCones.reflectionIso (power f k)
  let m (k : ℕ) := cofiberMap _ _ (h k)
  let c (k : ℕ) : convenientMappingCofiber (power f (k+1)) ⟶ convenientMappingCofiber (power f k) :=
    ⟨inv (reflection (power f (k+1))) ≫ m k ≫ reflection (power f k)⟩
  have fac (k : ℕ) : reflection (power f (k+1)) ≫ (c k).hom = m k ≫ reflection (power f k) :=
    IsIso.hom_inv_id_assoc _ _
  refine ⟨{ V := V, e := e, f := f, represents := ?_, c := c, induced := fac, incl := ?_ }⟩
  · intro k
    induction k with
    | zero => simp [power]
    | succ k ih =>
      rw [power,Functor.map_comp,hf,ih,Preadditive.nsmul_comp,Category.id_comp,
        smul_smul,pow_succ']
  · intro k
    apply ObjectProperty.hom_ext _
    change (cofiberInclusion (power f (k+1)).hom ≫ reflection _) ≫ (c k).hom = _
    rw [Category.assoc,fac]
    rfl

lemma mooreLimit (W : Moore P p X) : Nonempty (AdamsCompletionSpec.Limit W) := by
  letI := W.add
  obtain ⟨B,pr,hpr⟩ := Tower.products P W.obj
  obtain ⟨d,hd,_⟩ := hpr B (fun k => pr k - pr (k+1) ≫ W.down k)
  obtain ⟨A,i,hi⟩ := Tower.fiber P d
  obtain ⟨q,hq,_⟩ := hpr X W.q
  have hz : q ≫ d = 0 := by
    apply (hpr X (fun _ => 0)).unique
    · intro k
      rw [Category.assoc,hd,Preadditive.comp_sub,hq,← Category.assoc,hq]
      unfold Moore.q Moore.down
      rw [Category.assoc,← Functor.map_comp,W.incl,sub_self]
    · intro k
      exact Limits.zero_comp
  obtain ⟨x,hx⟩ := TowerRealization.liftTriangle hi q hz
  exact ⟨⟨B,pr,hpr,d,hd,A,i,hi,x,fun k => by rw [← Category.assoc,hx,hq]⟩⟩

lemma finiteDifference (G : ℕ → AddCommGrpCat.{u}) (d : ∀ k, G (k+1) ⟶ G k)
    (h : ∀ k, Finite (G k)) (a : ∀ k, G k) :
    ∃ b : ∀ k, G k, ∀ k, b k - d k (b (k+1)) = a k := by
  let f : ∀ k, (G (k+1) : Type u) ⟶ (G k : Type u) :=
    fun k => TypeCat.ofHom fun x => a k + d k x
  let F := Functor.ofOpSequence (X := fun k => (G k : Type u)) f
  haveI : ∀ j, Finite (F.obj j) := fun j => h j.unop
  haveI : ∀ j, Nonempty (F.obj j) := fun j => ⟨(0 : G j.unop)⟩
  obtain ⟨b,hb⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun k => b (.op k), fun k => sub_eq_iff_eq_add.mpr ?_⟩
  have e := hb (homOfLE (Nat.le_add_right k 1)).op
  unfold F at e
  rw [Functor.ofOpSequence_map_homOfLE_succ] at e
  exact e.symm

lemma finiteMiddle {A B C : AddCommGrpCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (n : ℕ) (hn : n ≠ 0) (fg : Module.Finite ℤ B)
    (ex : Function.Exact f g) (hf : ∀ a, f (n • a) = 0) (hg : ∀ b, n • g b = 0) :
    Finite B := by
  apply Module.finite_of_fg_torsion
  intro x
  obtain ⟨a,ha⟩ := (ex (n • x)).mp (by rw [map_nsmul,hg])
  refine ⟨⟨((n*n : ℕ) : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast mul_ne_zero hn hn)⟩,?_⟩
  change ((n*n : ℕ) : ℤ) • x = 0
  rw [natCast_zsmul,mul_smul,← ha,← map_nsmul,hf]

open private onSequential from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams

lemma mapMultiple [Preadditive Ho.{u}] (P : Presentation.{u}) (Y : Ho.{u}) (j : ℤ)
    (n : ℕ) (x : group Y j) :
    (homotopy j).map (n • 𝟙 Y) x = n • x := by
  letI := Triangles.additive.{u}.choose
  letI : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  letI : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  letI : HasBinaryProducts Ho.{u} := Adjunction.hasLimitsOfShape_of_equivalence P.comparison.inverse
  letI : HasBinaryBiproducts Ho.{u} := HasBinaryBiproducts.of_hasBinaryProducts
  have add (a b : Y ⟶ Y) := Tower.SmashEvaluation.addExact (homotopy j)
    (fun {A B} f => by
      obtain ⟨Z,g,hg⟩ := Tower.cofiber P f
      exact ⟨Z,g,Tower.triangleZero hg,Adams.triangleExact hg j⟩) a b x
  induction n with
  | zero =>
    have h := add 0 0
    rw [zero_add] at h
    rw [zero_smul,zero_smul]
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  | succ n ih =>
    rw [succ_nsmul,add,ih,(homotopy j).map_id,succ_nsmul]
    rfl

lemma onPower (W : Moore P p X) (j : ℤ) (k : ℕ) (x : stablePi W.V.obj j) :
    stablePiMap (power W.f k).hom j x = p.val ^ k • x := by
  letI := W.add
  let e := onSequential P j
  obtain ⟨y,rfl⟩ := (e.app W.V).addCommGroupIsoToAddEquiv.surjective x
  have h := ConcreteCategory.congr_hom (e.hom.naturality (power W.f k)) y
  change e.hom.app W.V ((homotopy j).map ((seq P).map (power W.f k)) y) =
    stablePiMap (power W.f k).hom j (e.hom.app W.V y) at h
  rw [W.represents,mapMultiple P,map_nsmul] at h
  exact h.symm

lemma finiteMoore (h : Bounds P X) (W : Moore P p X) (k : ℕ) (j : ℤ) :
    Finite (group (W.obj k) j) := by
  let e := P.comparison.inverse.mapIso W.e ≪≫
    (P.comparison.unitIso.app (TriangleSpec.L.obj W.V)).symm
  have fg (l : ℤ) : Module.Finite ℤ (stablePi W.V.obj l) :=
    finiteIso ((groups l).mapIso e ≪≫ (Triangles.πfac l).app W.V) (h.1 l)
  obtain ⟨hs,hseq,_⟩ := StableCones.exactness.{u}
  obtain ⟨l,rfl⟩ : ∃ l : ℤ, j = l+1 := ⟨j-1,by omega⟩
  obtain ⟨ex,ey,ez⟩ := (hseq (power W.f k)).2 l
  have hf := finiteExtension _ _ ey (fg (l+1)) (fg l)
  have : Finite ((stableGroupFunctor (l+1)).obj (convenientMappingCofiber (power W.f k))) :=
    finiteMiddle _ _ (p.val ^ k) (pow_ne_zero _ p.property.ne_zero) hf ey
      (fun a => by rw [← onPower W (l+1) k a]; exact (ex _).mpr ⟨a,rfl⟩)
      (fun b => by rw [← onPower W l k]; exact (ez _).mpr ⟨b,rfl⟩)
  exact Finite.of_injective _ ((onSequential P (l+1)).app
    (convenientMappingCofiber (power W.f k))).addCommGroupIsoToAddEquiv.injective

lemma mooreVanishes (h : Bounds P X) (W : Moore P p X) : W.vanishes :=
  fun j => finiteDifference (fun k => group (W.obj k) j)
    (fun k => (homotopy j).map (W.down k)) (fun k => finiteMoore h W k j)


open private transportExact from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams
open TowerRealization.FilteredSmash (naturalIso)

lemma boundaryExact {A B C : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : Triangle P f g) (j : ℤ) :
    ∃ δ : group C (j+1) ⟶ group A j,
      Function.Exact ((homotopy (j+1)).map g) δ ∧ Function.Exact δ ((homotopy j).map f) := by
  obtain ⟨U,V,w,a,b,c,l,r⟩ := h
  obtain ⟨hs,hseq,_⟩ := StableCones.exactness.{u}
  let i := onSequential P
  let A' := (homotopy j).mapIso a ≪≫ (i j).app _
  let C' := (homotopy (j+1)).mapIso c ≪≫ (i (j+1)).app _
  let d := stablePiMap (convenientBoundary w).hom (j+1) ≫ (hs.choose U.obj j).inv
  let δ := C'.hom ≫ d ≫ A'.inv
  have eq : δ ≫ A'.hom = C'.hom ≫ d := by
    unfold δ
    erw [Category.assoc C'.hom,Category.assoc d,A'.inv_hom_id,Category.comp_id]
  have h₁ := transportExact ((homotopy (j+1)).map g) δ _ _ _ C' A'
    (naturalIso (P := P) r _ (i _)) eq (((hseq w).2 j).2.1)
  have h₂ := transportExact δ ((homotopy j).map f) _ _ C' A' _
    eq (naturalIso (P := P) l _ (i _)) (((hseq w).2 j).2.2)
  exact ⟨δ,h₁,h₂⟩

lemma injectiveFiber {A B C : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : Triangle P f g) (j : ℤ) (sur : Function.Surjective ((homotopy (j+1)).map g)) :
    Function.Injective ((homotopy j).map f) := by
  obtain ⟨δ,h₁,h₂⟩ := boundaryExact h j
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (h₂ x).mp hx
  exact (h₁ y).mpr (sur y)

/-- Representability by spheres transports the countable product cone to
an ordinary product on each homotopy group. -/
lemma piProduct (P : Presentation.{u}) (Y : ℕ → Ho.{u}) (B : Ho.{u})
    (pr : ∀ k, B ⟶ Y k)
    (prod : ∀ Z : Ho.{u}, ∀ v : ∀ k, Z ⟶ Y k, ∃! u : Z ⟶ B, ∀ k, u ≫ pr k = v k)
    (j : ℤ) :
    Function.Bijective (fun x : group B j => fun k => (homotopy j).map (pr k) x) := by
  obtain ⟨S,_,a,h⟩ := Tower.sphereTests P j
  constructor
  · intro x y e
    obtain ⟨f,rfl⟩ := (h B).2 x
    obtain ⟨g,rfl⟩ := (h B).2 y
    have w : f = g := by
      apply (prod _ (fun k => g ≫ pr k)).unique _ (fun _ => rfl)
      intro k
      apply (h _).1
      simp only [Functor.map_comp,ConcreteCategory.comp_apply]
      exact congrFun e k
    rw [w]
  · intro v
    choose f hf using fun k => (h _).2 (v k)
    obtain ⟨u,hu,_⟩ := prod _ f
    refine ⟨(homotopy j).map u a,funext fun k => ?_⟩
    change (homotopy j).map (pr k) ((homotopy j).map u a) = v k
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,hu]
    exact hf k

lemma piAdditive [Preadditive Ho.{u}] (P : Presentation.{u}) (j : ℤ) :
    (homotopy j).Additive := by
  letI := Triangles.additive.{u}.choose
  letI : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  letI : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  letI : HasBinaryProducts Ho.{u} := Adjunction.hasLimitsOfShape_of_equivalence P.comparison.inverse
  letI : HasBinaryBiproducts Ho.{u} := HasBinaryBiproducts.of_hasBinaryProducts
  constructor
  intro Y Z a b
  ext x
  exact Tower.SmashEvaluation.addExact (homotopy j)
    (fun {A B} f => by
      obtain ⟨C,g,hg⟩ := Tower.cofiber P f
      exact ⟨C,g,Tower.triangleZero hg,Adams.triangleExact hg j⟩) a b x

lemma milnor [Preadditive Ho.{u}] (Y : ℕ → Ho.{u}) (d : ∀ k, Y (k+1) ⟶ Y k)
    {B : Ho.{u}} (pr : ∀ k, B ⟶ Y k)
    (prod : ∀ Z : Ho.{u}, ∀ v : ∀ k, Z ⟶ Y k, ∃! u : Z ⟶ B, ∀ k, u ≫ pr k = v k)
    {A : Ho.{u}} {i : A ⟶ B} {f : B ⟶ B}
    (formula : ∀ k, f ≫ pr k = pr k - pr (k+1) ≫ d k)
    (tri : Triangle P i f) (j : ℤ)
    (van : ∀ a : ∀ k, group (Y k) (j+1), ∃ b : ∀ k, group (Y k) (j+1),
      ∀ k, b k - (homotopy (j+1)).map (d k) (b (k+1)) = a k) :
    ∀ a : ∀ k, group (Y k) j, (∀ k, (homotopy j).map (d k) (a (k+1)) = a k) →
      ∃! x : group A j, ∀ k, (homotopy j).map (i ≫ pr k) x = a k := by
  have h := piProduct P Y B pr prod
  have eq (l : ℤ) (y : group B l) (k : ℕ) :
      (homotopy l).map (pr k) ((homotopy l).map f y) =
      (homotopy l).map (pr k) y -
        (homotopy l).map (d k) ((homotopy l).map (pr (k+1)) y) := by
    have := piAdditive P l
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,formula,
      (homotopy l).map_sub,Functor.map_comp]
    rfl
  have sur : Function.Surjective ((homotopy (j+1)).map f) := by
    intro z
    obtain ⟨b,hb⟩ := van (fun k => (homotopy (j+1)).map (pr k) z)
    obtain ⟨y,rfl⟩ := (h (j+1)).2 b
    refine ⟨y,(h _).1 (funext fun k => (eq _ y k).trans (hb k))⟩
  intro a ha
  obtain ⟨y,rfl⟩ := (h j).2 a
  have hy : (homotopy j).map f y = 0 := by
    apply (h j).1
    funext k
    exact (eq _ y k).trans ((sub_eq_zero.mpr (ha k).symm).trans (map_zero _).symm)
  obtain ⟨x,hx⟩ := (Adams.triangleExact tri j y).mp hy
  change (homotopy j).map i x = y at hx
  subst y
  refine ⟨x,fun k => by rw [Functor.map_comp]; rfl,?_⟩
  intro z hz
  apply injectiveFiber tri j sur
  apply (h j).1
  funext k
  have hk := hz k
  rw [Functor.map_comp] at hk
  exact hk

lemma mooreClasses (h : Bounds P X) (W : Moore P p X) (N : AdamsCompletionSpec.Limit W)
    (j : ℤ) (a : ∀ k, group (W.obj k) j)
    (ha : ∀ k, (homotopy j).map (W.down k) (a (k+1)) = a k) :
    ∃! x : group N.target j, ∀ k, (homotopy j).map (N.into ≫ N.pr k) x = a k := by
  letI := W.add
  exact milnor W.obj W.down N.pr N.product N.formula N.limit j (mooreVanishes h W _) a ha

variable {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
  {D : Resolution F X} (T : Quotients D)

lemma zeroOfId {Y : Ho.{u}} {q : X ⟶ Y} (t : Triangle P (𝟙 X) q) (j : ℤ) : Subsingleton (group Y j) := by
  obtain ⟨l,rfl⟩ : ∃ l : ℤ, j = l+1 := ⟨j-1,by omega⟩
  obtain ⟨δ,h₁,h₂⟩ := boundaryExact t l
  apply subsingleton_of_forall_eq 0
  intro x
  have hx := (h₂ (δ x)).mpr ⟨x,rfl⟩
  rw [(homotopy l).map_id] at hx
  obtain ⟨y,rfl⟩ := (h₁ x).mp hx
  apply (Adams.triangleExact t _ y).mpr
  exact ⟨y,by rw [(homotopy _).map_id]; rfl⟩

lemma adamsZero (j : ℤ) : Subsingleton (group (T.obj 0) j) :=
  zeroOfId (X := X) (T.cofiber 0) j

lemma finiteQuotients (j : ℤ) (h : ∀ s, Finite (group (layer F X s) j)) (s : ℕ) :
    Finite (group (T.obj s) j) := by
  induction s with
  | zero =>
    have := adamsZero T j
    infer_instance
  | succ s ih =>
    letI := Fintype.ofFinite (group (layer F X s) j)
    letI := Fintype.ofFinite (group (T.obj s) j)
    letI := AddGroup.fintypeOfKerLeRange ((homotopy j).map (T.incl s)).hom
      ((homotopy j).map (T.down s)).hom
      (fun x hx => (Adams.triangleExact (T.successive s) j x).mp hx)
    infer_instance

lemma adamsVanishes (h : ∀ j s, Finite (group (layer F X s) j)) : derivedVanishes T :=
  fun j => finiteDifference (fun k => group (T.obj k) j)
    (fun k => (homotopy j).map (T.down k)) (finiteQuotients T j (h j))

lemma adamsClasses (L : Completion T) (h : derivedVanishes T)
    (j : ℤ) (a : ∀ s, group (T.obj s) j)
    (ha : ∀ s, (homotopy j).map (T.down s) (a (s+1)) = a s) :
    ∃! x : group L.target j, ∀ s, (homotopy j).map (L.into ≫ L.pr s) x = a s := by
  letI := L.add
  exact milnor T.obj T.down L.pr L.product L.formula L.limit j (h _) a ha

theorem moorePart (P : Presentation.{u}) (p : Nat.Primes) (X : Ho.{u}) (h : Input P X) :
    Bounds P X ∧ ∃ (W : Moore P p X), Nonempty (AdamsCompletionSpec.Limit W) ∧ W.vanishes := by
  obtain ⟨W⟩ := moore P p X
  exact ⟨bounds h,W,mooreLimit W,mooreVanishes (bounds h) W⟩


open MonoidalCategory

lemma rightAdditive [Preadditive Ho.{u}] (P : Presentation.{u}) (Y : Ho.{u}) :
    letI := P.derived
    (tensorRight Y).Additive := by
  letI := P.derived
  letI := Triangles.additive.{u}.choose
  letI : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  letI : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  letI : HasBinaryProducts Ho.{u} := Adjunction.hasLimitsOfShape_of_equivalence P.comparison.inverse
  letI : HasBinaryBiproducts Ho.{u} := HasBinaryBiproducts.of_hasBinaryProducts
  constructor
  intro A B f g
  let Z := A ⊗ Y
  let H := tensorRight Y ⋙ preadditiveCoyoneda.obj (Opposite.op Z)
  have ex : ∀ {U V : Ho.{u}} (a : U ⟶ V), ∃ (D : Ho.{u}) (b : V ⟶ D),
      a ≫ b = 0 ∧ Function.Exact (H.map a) (H.map b) := by
    intro U V a
    obtain ⟨D,b,hb⟩ := Tower.cofiber P a
    refine ⟨D,b,Tower.triangleZero hb,?_⟩
    have t := Tower.smashTriangle hb Y
    intro x
    change (x : Z ⟶ smash P V Y) ≫ right P b Y = 0 ↔
      ∃ w : Z ⟶ smash P U Y, w ≫ right P a Y = x
    constructor
    · exact TowerRealization.liftTriangle t x
    · rintro ⟨w,rfl⟩
      rw [Category.assoc,Tower.triangleZero t,comp_zero]
  have h := Tower.SmashEvaluation.addExact H ex f g (𝟙 Z)
  change 𝟙 Z ≫ (tensorRight Y).map (f+g) =
    𝟙 Z ≫ (tensorRight Y).map f + 𝟙 Z ≫ (tensorRight Y).map g at h
  simpa only [Category.id_comp] using h

lemma killInsert [Preadditive Ho.{u}] (R : StableRing P E) (h : ModPrime p E)
    (Y : Ho.{u}) : p.val • insert P R Y = 0 := by
  obtain ⟨x,hx⟩ := TowerSpheres.unitTest P Tower.sphereTests
  have := piAdditive P 0
  have he : p.val • AdamsSpec.unit P R = 0 := by
    apply (hx E).1
    change (homotopy 0).map (p.val • AdamsSpec.unit P R) x = (homotopy 0).map 0 x
    rw [(homotopy 0).map_nsmul, (homotopy 0).map_zero]
    change p.val • (homotopy 0).map (AdamsSpec.unit P R) x = 0
    apply h.1.some.injective
    rw [map_nsmul,map_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  letI := P.derived
  have := rightAdditive P Y
  change p.val • ((λ_ Y).inv ≫ (tensorRight Y).map (AdamsSpec.unit P R)) = 0
  rw [← Preadditive.comp_nsmul,← (tensorRight Y).map_nsmul,he,
    (tensorRight Y).map_zero,comp_zero]

lemma powerLift [Preadditive Ho.{u}] (D : Resolution F X) (h : ModPrime p E) (s : ℕ) :
    ∃ a : X ⟶ stage F X s, a ≫ toInput D s = p.val ^ s • 𝟙 X := by
  induction s with
  | zero => exact ⟨𝟙 X,by simp [toInput]⟩
  | succ s ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := TowerRealization.liftTriangle (D.triangles s) (p.val • a)
      (by rw [Preadditive.nsmul_comp,← Preadditive.comp_nsmul,killInsert R h,comp_zero])
    exact ⟨b,by rw [toInput,← Category.assoc,hb,Preadditive.nsmul_comp,ha,smul_smul,pow_succ']⟩

lemma factorMoore (W : Moore P p X) (h : ModPrime p E) (s : ℕ) :
    ∃ b : W.obj s ⟶ T.obj s, W.q s ≫ b = T.q s := by
  letI := W.add
  have t : Triangle P (p.val ^ s • 𝟙 X) (W.q s) := by
    refine ⟨W.V,W.V,power W.f s,W.e,W.e,Iso.refl _,?_,Category.comp_id _⟩
    rw [W.represents,Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]
  obtain ⟨a,ha⟩ := powerLift D h s
  exact TowerRealization.extendTriangle t (T.q s) (by
    rw [← ha,Category.assoc,Tower.triangleZero (T.cofiber s),comp_zero])

open IndexGeometry.TOP05.Sequential

lemma whitehead (P : Presentation.{u}) {A B : Ho.{u}} (f : A ⟶ B)
    (hf : ∀ j, Function.Bijective ((homotopy j).map f)) : IsIso f := by
  obtain ⟨_,_,U,V,w,a,b,_,l,_⟩ := Tower.cofiber P f
  have hw : stableEquivalences w := by
    intro j
    let e := onSequential P j
    let i := (homotopy j).mapIso a ≪≫ e.app U
    let k := (homotopy j).mapIso b ≪≫ e.app V
    have eq : (stableGroupFunctor j).map w = i.inv ≫ (homotopy j).map f ≫ k.hom := by
      rw [show (homotopy j).map f ≫ k.hom = i.hom ≫ (stableGroupFunctor j).map w from
        naturalIso (P := P) l j e, i.inv_hom_id_assoc]
    have : IsIso ((homotopy j).map f) := (ConcreteCategory.isIso_iff_bijective _).mpr (hf j)
    change IsIso ((stableGroupFunctor j).map w)
    rw [eq]
    infer_instance
  have : IsIso (localizeSpectrum.map w) := stableEquivalences.Q_inverts _ hw
  have eq : f = a.hom ≫ (seq P).map w ≫ b.inv := by
    rw [← Category.assoc,← l,Category.assoc,b.hom_inv_id,Category.comp_id]
  rw [eq,Functor.comp_map]
  infer_instance

lemma killQuotient [Preadditive Ho.{u}] (h : ModPrime p E) (s : ℕ) :
    p.val ^ s • 𝟙 (T.obj s) = 0 := by
  induction s with
  | zero =>
    have iz : IsIso (0 : T.obj 0 ⟶ T.obj 0) := by
      apply whitehead P
      intro j
      have := adamsZero T j
      exact Function.bijective_of_subsingleton _
    apply (cancel_mono (0 : T.obj 0 ⟶ T.obj 0)).mp
    rw [comp_zero,comp_zero]
  | succ s ih =>
    obtain ⟨x,hx⟩ := TowerRealization.liftTriangle (T.successive s)
      (p.val ^ s • 𝟙 (T.obj (s+1))) (by
        rw [Preadditive.nsmul_comp,Category.id_comp]
        simpa only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] using
          congrArg (fun u => T.down s ≫ u) ih)
    have hk : p.val • 𝟙 (layer F X s) = 0 := by
      letI := P.derived
      letI : MonObj E := R
      obtain ⟨g,hg⟩ := TowerRealization.extend E (𝟙 (E ⊗ stage F X s))
      change insert P R (layer F X s) ≫ g = 𝟙 (layer F X s) at hg
      rw [← hg,← Preadditive.nsmul_comp,killInsert R h,zero_comp]
    have hc : p.val • x = 0 := by
      simpa only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] using
        congrArg (fun u => x ≫ u) hk
    rw [pow_succ',← smul_smul,← hx,← Preadditive.nsmul_comp,hc,zero_comp]

open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open private cofiberBoundary_natural from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

variable (W : Moore P p X) (N : AdamsCompletionSpec.Limit W)
def bd (k : ℕ) : W.obj k ⟶ (seq P).obj (convenientSuspension W.V) :=
  (seq P).map (convenientBoundary (power W.f k))

lemma bdStep (k : ℕ) :
    W.down k ≫ bd W k = bd W (k+1) ≫ (seq P).map (convenientSuspendedMap W.f) := by
  unfold Moore.down bd
  rw [← Functor.map_comp,← Functor.map_comp]
  apply congrArg (seq P).map
  apply ObjectProperty.hom_ext _
  have := StableCones.reflectionIso (power W.f (k+1))
  apply (cancel_epi (reflection (power W.f (k+1)))).mp
  have b {U V : ConvenientSpectrum.{u}} (g : U ⟶ V) :
      reflection g ≫ (convenientBoundary g).hom = cofiberBoundary g.hom :=
    spectrumReflectionDesc_fac _ (F := convenientSuspension U) _
  change reflection _ ≫ (W.c k).hom ≫ (convenientBoundary _).hom =
    reflection _ ≫ (convenientBoundary _).hom ≫ suspendedMap W.f.hom
  rw [← Category.assoc,W.induced,Category.assoc,b,← Category.assoc,b]
  exact (cofiberBoundary_natural _ _ _).symm

open Functor in
lemma suspendedScalar : letI := W.add
    (seq P).map (convenientSuspendedMap W.f) = p.val • 𝟙 _ := by
  letI := W.add
  obtain ⟨E',⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{u}
  let G := P.comparison.symm.trans (E'.trans P.comparison)
  let v : suspensionFunctor ⋙ seq P ≅ seq P ⋙ G.functor :=
    isoWhiskerRight α P.comparison.functor ≪≫ isoWhiskerLeft localizeSpectrum
      ((Functor.leftUnitor _).symm ≪≫ isoWhiskerRight P.comparison.unitIso
        (E'.functor ⋙ P.comparison.functor))
  letI := Triangles.additive.{u}.choose
  letI : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  letI : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  letI : HasBinaryProducts Ho.{u} := Adjunction.hasLimitsOfShape_of_equivalence P.comparison.inverse
  letI : HasBinaryBiproducts Ho.{u} := HasBinaryBiproducts.of_hasBinaryProducts
  have : G.functor.Additive := Functor.additive_of_preserves_binary_products _
  have h := W.represents 1
  simp only [power,Category.comp_id,pow_one] at h
  apply (cancel_mono (v.hom.app W.V)).mp
  change (suspensionFunctor ⋙ seq P).map W.f ≫ _ = _
  erw [v.hom.naturality,Functor.comp_map,h,G.functor.map_nsmul,G.functor.map_id,
    Preadditive.comp_nsmul,Preadditive.nsmul_comp,Category.id_comp,Category.comp_id]

lemma bdFactor {Z : Ho.{u}} (k : ℕ) (y : W.obj k ⟶ Z) :
    letI := W.add
    W.q k ≫ y = 0 → ∃ x, bd W k ≫ x = y := by
  letI := W.add
  letI := Triangles.additive.{u}.choose
  intro hy
  have hz : (seq P).map (convenientCofiberInclusion (power W.f k)) ≫ y = 0 := by
    apply (cancel_epi W.e.hom).mp
    rw [← Category.assoc,comp_zero]
    exact hy
  let w := power W.f k
  let L := TriangleSpec.L.{u}
  exact TowerRealization.transportExtensions P.comparison.functor
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (f := L.map (convenientCofiberInclusion w)) (g := L.map (convenientBoundary w))
    (i := (seq P).map (convenientCofiberInclusion w)) (q := bd W k)
    (by simp; rfl) (by simp; rfl) (P.comparison.counitIso.app Z).symm
    ((Triangles.exactness _ w).2.1 _).1 y hz

def res (k : ℕ) := N.into ≫ N.pr k

lemma resStep (k : ℕ) : res W N (k+1) ≫ W.down k = res W N k := by
  letI := W.add
  have e := congrArg (fun f => f ≫ N.pr k) (Tower.triangleZero N.limit)
  rw [Category.assoc,N.formula,Preadditive.comp_sub,zero_comp] at e
  rw [res,Category.assoc]
  exact (sub_eq_zero.mp e).symm

lemma resNull {Z : Ho.{u}} (s : ℕ) (k : ℕ) (y : W.obj k ⟶ Z) :
    letI := W.add
    W.q k ≫ y = 0 → p.val ^ s • 𝟙 Z = 0 → res W N k ≫ y = 0 := by
  letI := W.add
  intro hy hz
  obtain ⟨x,rfl⟩ := bdFactor W k y hy
  suffices ∀ k, ∃ z, res W N k ≫ bd W k = p.val ^ s • z by
    obtain ⟨z,hz'⟩ := this k
    rw [← Category.assoc,hz',Preadditive.nsmul_comp]
    simpa only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] using
      congrArg (fun u => (z ≫ x) ≫ u) hz
  clear hz
  induction s with
  | zero => exact fun k => ⟨_,by rw [pow_zero,one_smul]⟩
  | succ s ih =>
    intro n
    obtain ⟨z,hz⟩ := ih (n+1)
    refine ⟨z,?_⟩
    rw [← resStep W N n,Category.assoc,bdStep,suspendedScalar,Preadditive.comp_nsmul,
      Category.comp_id,Preadditive.comp_nsmul,hz,smul_smul,pow_succ']

lemma comparisonMap (L : Completion T) (h : ModPrime p E) :
    ∃ a : N.target ⟶ L.target, (∀ s, N.compare ≫ a ≫ L.into ≫ L.pr s = T.q s) ∧
      ∃ g : ∀ s, W.obj s ⟶ T.obj s, (∀ s, W.q s ≫ g s = T.q s) ∧
        ∀ s, a ≫ L.into ≫ L.pr s = res W N s ≫ g s := by
  letI := W.add
  choose b hb using factorMoore T W h
  let v (s : ℕ) := res W N s ≫ b s
  have hv (s : ℕ) : v (s+1) ≫ T.down s = v s := by
    have hz : W.q (s+1) ≫ (b (s+1) ≫ T.down s - W.down s ≫ b s) = 0 := by
      have hc : W.q (s+1) ≫ W.down s = W.q s := by
        unfold Moore.q Moore.down
        rw [Category.assoc,← Functor.map_comp,W.incl]
      rw [Preadditive.comp_sub,← Category.assoc,hb,T.comm,← Category.assoc,hc,hb,sub_self]
    have he := resNull W N s _ _ hz (killQuotient T h s)
    rw [Preadditive.comp_sub,← Category.assoc,← Category.assoc (res W N (s+1)) (W.down s),
      resStep] at he
    exact sub_eq_zero.mp he
  obtain ⟨a,ha⟩ := Tower.Completed.assembleLimit L v hv
  refine ⟨a,fun s => ?_,b,hb,ha⟩
  rw [ha]
  unfold v res
  rw [← Category.assoc,N.compatible,hb]

/-- Equip the Adams limit with the map from X induced by the comparison. -/
lemma underInput (h : ModPrime p E) :
    ∃ (L : Completion T) (a : N.target ⟶ L.target), N.compare ≫ a = L.compare := by
  obtain ⟨L⟩ := Tower.completion T
  obtain ⟨a,ha,_⟩ := comparisonMap T W N L h
  exact ⟨{ L with compare := N.compare ≫ a, compatible := fun s => by rw [Category.assoc]; exact ha s },a,rfl⟩

lemma separate {B : Type u} [AddCommGroup B] [Module.Finite ℤ B]
    (p k : ℕ) (b : B) (hb : p^k • b = 0) (hd : ∀ n : ℕ, ∃ c, p^n • c = b) : b = 0 := by
  let f : Module.End ℤ B := p • 1
  have e (n : ℕ) (x : B) : (f ^ n) x = p^n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,pow_succ',← smul_smul]
      rfl
  obtain ⟨m,hm⟩ := (Filter.eventually_atTop.1
    (Module.End.eventually_disjoint_ker_pow_range_pow f))
  let l := m+k
  apply (Submodule.disjoint_def.mp (hm l (by unfold l; omega))) (x := b)
  · rw [LinearMap.mem_ker,e,show l=m+k from rfl,pow_add,← smul_smul,hb,smul_zero]
  · obtain ⟨x,hx⟩ := hd l
    exact ⟨x,(e _ _).trans hx⟩

lemma mooreDense (h : Bounds P X) (j : ℤ) (x : group N.target j) (k : ℕ) :
    ∃ y : group X j, (homotopy j).map (W.q k) y = (homotopy j).map (res W N k) x := by
  letI := W.add
  let B := (seq P).obj (convenientSuspension W.V)
  have fg : Module.Finite ℤ (group B j) := by
    let e := P.comparison.inverse.mapIso W.e ≪≫
      (P.comparison.unitIso.app (TriangleSpec.L.obj W.V)).symm
    exact finiteIso ((groups (j-1)).mapIso e ≪≫ (FiniteGeneration.suspended W.V j).some.symm ≪≫
      (Triangles.πfac j).app _ ≪≫ ((onSequential P j).app _).symm) (h.1 _)
  let z (l : ℕ) := (homotopy j).map (res W N l ≫ bd W l) x
  have step (l : ℕ) : p.val • z (l+1) = z l := by
    have := piAdditive P j
    unfold z
    rw [← resStep W N l,Category.assoc,bdStep,suspendedScalar,Preadditive.comp_nsmul,
      Category.comp_id,Preadditive.comp_nsmul,(homotopy j).map_nsmul]
    rfl
  have iter (l n : ℕ) : p.val^n • z (l+n) = z l := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← smul_smul,← Nat.add_assoc,step,ih]
  have zero : Subsingleton (group (W.obj 0) j) := by
    have tri : Triangle P (𝟙 X) (W.q 0) := by
      refine ⟨W.V,W.V,power W.f 0,W.e,W.e,Iso.refl _,?_,Category.comp_id _⟩
      rw [power,(seq P).map_id,Category.id_comp,Category.comp_id]
    exact zeroOfId tri j
  have hz : z k = 0 := by
    apply separate p.val k _ _ (fun n => ⟨_,iter k n⟩)
    rw [show p.val^k • z k = z 0 by simpa only [Nat.zero_add] using iter 0 k]
    unfold z
    rw [Functor.map_comp,ConcreteCategory.comp_apply,zero.elim ((homotopy j).map (res W N 0) x) 0,
      map_zero]
  let e : seq P ⋙ homotopy j ≅ TriangleSpec.L ⋙ groups j :=
    onSequential P j ≪≫ (Triangles.πfac j).symm
  let w := power W.f k
  let g := convenientCofiberInclusion w
  have ex := transportExact ((homotopy j).map ((seq P).map g)) ((homotopy j).map (bd W k))
    _ _ (e.app _) (e.app _) (e.app _) (e.hom.naturality g)
      (e.hom.naturality (convenientBoundary w)) (exactGroups w j)
  obtain ⟨y,hy⟩ := (ex ((homotopy j).map (res W N k) x)).mp (by
    unfold z at hz
    rw [Functor.map_comp] at hz
    exact hz)
  refine ⟨(homotopy j).map W.e.inv y,?_⟩
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,Moore.q,W.e.inv_hom_id_assoc]
  exact hy


/-- Comparison of complete separated groups by two filtrations on a common
dense source. A stage on the left may be needed arbitrarily far down on the right. -/
lemma compareClasses {A B C : AddCommGrpCat.{u}} {U V : ℕ → AddCommGrpCat.{u}}
    (q : ∀ n, A ⟶ U n) (r : ∀ n, A ⟶ V n)
    (b : ∀ n, B ⟶ U n) (c : ∀ n, C ⟶ V n)
    (d : ∀ n, U (n+1) ⟶ U n) (e : ∀ n, V (n+1) ⟶ V n)
    (f : B ⟶ C) (g : ∀ n, U n ⟶ V n)
    (qstep : ∀ n, q (n+1) ≫ d n = q n) (rstep : ∀ n, r (n+1) ≫ e n = r n)
    (bstep : ∀ n, b (n+1) ≫ d n = b n) (cstep : ∀ n, c (n+1) ≫ e n = c n)
    (unit : ∀ n, q n ≫ g n = r n) (comp : ∀ n, f ≫ c n = b n ≫ g n)
    (complete : ∀ a : ∀ n, U n, (∀ n, d n (a (n+1)) = a n) →
      ∃! x : B, ∀ n, b n x = a n)
    (sep : ∀ x y : C, (∀ n, c n x = c n y) → x = y)
    (denseB : ∀ x : B, ∀ n, ∃ y, q n y = b n x)
    (denseC : ∀ x : C, ∀ n, ∃ y, r n y = c n x)
    (cofinal : ∀ n, ∃ m, ∀ y, r m y = 0 → q n y = 0) :
    Function.Bijective f := by
  have lower {Z : AddCommGrpCat.{u}} (v : ∀ n, Z ⟶ V n)
      (hv : ∀ n, v (n+1) ≫ e n = v n)
      (x : Z) (y : A) {n m : ℕ} (h : n ≤ m) (hy : r m y = v m x) : r n y = v n x := by
    induction h with
    | refl => exact hy
    | step h ih =>
      apply ih
      rw [← rstep _,← hv _,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,hy]
  choose m hm using cofinal
  have eq (n : ℕ) (x y : A) (h : r (m n) x = r (m n) y) : q n x = q n y :=
    sub_eq_zero.mp (by rw [← map_sub]; exact hm n _ (by rw [map_sub,h,sub_self]))
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply (complete (fun n => b n x) (fun n => ConcreteCategory.congr_hom (bstep n) x)).unique
      (fun n => rfl)
    intro n
    let t := max n (m n)
    obtain ⟨y,hy⟩ := denseB x t
    have hr : r t y = c t 0 := by
      rw [← unit,ConcreteCategory.comp_apply,hy,← ConcreteCategory.comp_apply,← comp,
        ConcreteCategory.comp_apply,hx]
    have hq : q n 0 = q n y := (eq n y 0 (by
      rw [map_zero, lower c cstep 0 y (le_max_right n (m n)) hr,map_zero])).symm
    have left (a : ℕ) (ha : n ≤ a) (h : q a y = b a x) : q n y = b n x := by
      induction ha with
      | refl => exact h
      | step _ ih =>
        apply ih
        rw [← qstep _,← bstep _,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,h]
    rw [map_zero,← left t (le_max_left _ _) hy,← hq,map_zero]
  · intro x
    choose y hy using denseC x
    let a (n : ℕ) := q n (y (m n))
    have approx (n l : ℕ) (h : m n ≤ l) : q n (y l) = a n :=
      eq _ _ _ ((lower c cstep _ _ h (hy l)).trans (hy _).symm)
    have closed (n : ℕ) : d n (a (n+1)) = a n := by
      let l := max (m n) (m (n+1))
      rw [← approx (n+1) l (le_max_right _ _),← ConcreteCategory.comp_apply,qstep,
        approx n l (le_max_left _ _)]
    obtain ⟨z,hz,_⟩ := complete a closed
    refine ⟨z,sep _ _ (fun n => ?_)⟩
    let l := max (m n) n
    rw [← ConcreteCategory.comp_apply,comp,ConcreteCategory.comp_apply,hz,
      ← approx n l (le_max_left _ _),← ConcreteCategory.comp_apply,unit]
    exact lower c cstep _ _ (le_max_right _ _) (hy l)

def Dense : Prop :=
  ∀ (j : ℤ) (a : ∀ s, group (T.obj s) j),
    (∀ s, (homotopy j).map (T.down s) (a (s+1)) = a s) →
      ∀ s, ∃ y, (homotopy j).map (T.q s) y = a s

def Cofinal (p : Nat.Primes) (D : Resolution F X) : Prop :=
  ∀ (j : ℤ) (k : ℕ), ∃ s, ∀ x : group (stage F X s) j,
    ∃ y : group X j, p.val^k • y = (homotopy j).map (toInput D s) x

lemma comparisonOf (h : ModPrime p E) (hb : Bounds P X)
    (fin : ∀ j s, Finite (group (layer F X s) j)) (den : Dense T) (cof : Cofinal p D) :
    ∃ (L : Completion T) (a : N.target ≅ L.target), derivedVanishes T ∧
      N.compare ≫ a.hom = L.compare ∧ ∀ j : ℤ, Function.Bijective ((homotopy j).map a.hom) := by
  obtain ⟨L⟩ := Tower.completion T
  obtain ⟨a,ha,g,hg,e⟩ := comparisonMap T W N L h
  have van := adamsVanishes T fin
  let c (s : ℕ) := L.into ≫ L.pr s
  have hc (s : ℕ) : c (s+1) ≫ T.down s = c s := by
    letI := L.add
    have hz := congrArg (fun f => f ≫ L.pr s) (Tower.triangleZero L.limit)
    rw [Category.assoc,L.formula,Preadditive.comp_sub,zero_comp] at hz
    unfold c; rw [Category.assoc]
    exact (sub_eq_zero.mp hz).symm
  have bij (j : ℤ) : Function.Bijective ((homotopy j).map a) := by
    let H := homotopy.{u} j
    have compat (x : group L.target j) (s : ℕ) :
        H.map (T.down s) (H.map (c (s+1)) x) = H.map (c s) x := by
      rw [← ConcreteCategory.comp_apply,← H.map_comp,hc]
    refine compareClasses (U := fun n => group (W.obj n) j) (V := fun n => group (T.obj n) j)
      (fun n => H.map (W.q n)) (fun n => H.map (T.q n))
      (fun n => H.map (res W N n)) (fun n => H.map (c n))
      (fun n => H.map (W.down n)) (fun n => H.map (T.down n))
      (H.map a) (fun n => H.map (g n)) ?_ ?_ ?_ ?_ ?_ ?_
      (mooreClasses hb W N j) ?_ (mooreDense W N hb j)
      (fun x => den j (fun s => H.map (c s) x) (compat x)) ?_
    · intro n
      rw [← H.map_comp]
      unfold Moore.q Moore.down
      rw [Category.assoc,← Functor.map_comp,W.incl]
    · intro n; rw [← H.map_comp,T.comm]
    · intro n; rw [← H.map_comp,resStep]
    · intro n; rw [← H.map_comp,hc]
    · intro n; rw [← H.map_comp,hg]
    · intro n; rw [← H.map_comp,← H.map_comp]; exact congrArg H.map (e n)
    · intro x y eq
      exact (adamsClasses T L van j _ (compat y)).unique eq (fun _ => rfl)
    · intro k
      obtain ⟨s,hs⟩ := cof j k
      refine ⟨s,fun y hy => ?_⟩
      obtain ⟨x,rfl⟩ := (Adams.triangleExact (T.cofiber s) j y).mp hy
      obtain ⟨z,hz⟩ := hs x
      letI := W.add
      have tri : Triangle P (p.val^k • 𝟙 X) (W.q k) := by
        refine ⟨W.V,W.V,power W.f k,W.e,W.e,Iso.refl _,?_,Category.comp_id _⟩
        rw [W.represents,Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]
      exact (Adams.triangleExact tri j _).mpr ⟨z,(mapMultiple P _ _ _ z).trans hz⟩
  have := whitehead P a bij
  exact ⟨{ L with compare := N.compare ≫ a, compatible := fun s => by rw [Category.assoc]; exact ha s },
    asIso a,van,rfl,bij⟩


open TowerSpec.Multiplication
variable (A : Data D)

/-- A uniform divisibility estimate on every tail of the resolution. -/
def Deep (p : Nat.Primes) : Prop :=
  ∀ (s : ℕ) (n : ℤ) (k : ℕ), ∃ t : ℕ,
    ∀ (x : A.cpl.D (s+t) n) (y : A.cpl.D s n), Couples.Down A.cpl n s (s+t) x y →
      ∃ z, p.val^k • z = y

lemma cofinalOfDeep (h : Deep A p) : Cofinal p D := by
  intro j
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, j = -n := ⟨-j,by omega⟩
  intro k
  obtain ⟨t,ht⟩ := h 0 n k
  erw [show ((0:ℕ):ℤ) + (t:ℤ) = (t:ℤ) by omega] at ht
  refine ⟨t,fun x => ?_⟩
  obtain ⟨y,hy⟩ := Couples.Down.total (C := A.cpl) (n := n) (a := 0) (b := t) (by omega) x
  obtain ⟨z,hz⟩ := ht x y hy
  have e := Tower.Symbols.down A.laws hy
  refine ⟨z,?_⟩
  change (homotopy (-n)).map (𝟙 X) y = (homotopy (-n)).map (toInput D t) x at e
  rw [(homotopy _).map_id] at e
  exact hz.trans e

lemma killLayer [Preadditive Ho.{u}] (R : StableRing P E) (h : ModPrime p E) (Y : Ho.{u}) :
    p.val • 𝟙 (smash P E Y) = 0 := by
  letI := P.derived
  letI : MonObj E := R
  obtain ⟨g,hg⟩ := TowerRealization.extend E (𝟙 (E ⊗ Y))
  change insert P R (smash P E Y) ≫ g = 𝟙 (smash P E Y) at hg
  rw [← hg,← Preadditive.nsmul_comp,killInsert R h,zero_comp]

lemma layerTorsion (R : StableRing P E) (h : ModPrime p E) (Y : Ho.{u}) (j : ℤ)
    (a : group (smash P E Y) j) : p.val • a = 0 := by
  letI := Triangles.additive.{u}.choose
  letI : Preadditive Ho.{u} := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
  have := piAdditive P j
  rw [← mapMultiple P _ _ _ a,killLayer R h,(homotopy j).map_zero]
  rfl

def StagesFG (F : Fiber P R) (X : Ho.{u}) : Prop :=
  ∀ (s : ℕ) (j : ℤ), Module.Finite ℤ (group (stage F X s) j)

lemma finiteLayers (h : ModPrime p E) (D : Resolution F X) (fg : StagesFG F X)
    (j : ℤ) (s : ℕ) : Finite (group (layer F X s) j) := by
  obtain ⟨l,rfl⟩ : ∃ l : ℤ, j = l+1 := ⟨j-1,by omega⟩
  obtain ⟨δ,ex,_⟩ := boundaryExact (D.triangles s) l
  have hfg : Module.Finite ℤ (group (layer F X s) (l+1)) := finiteExtension _ _ ex (fg s (l+1)) (fg (s+1) l)
  apply Module.finite_of_fg_torsion
  intro x
  refine ⟨⟨(p.val : ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast p.property.ne_zero)⟩,?_⟩
  change (p.val : ℤ) • x = 0
  rw [natCast_zsmul]
  exact layerTorsion R h _ _ x

lemma permanentLift (h : ModPrime p E) (fg : StagesFG F X) (deep : Deep A p)
    (s : ℕ) (n : ℤ) (a : A.cpl.E s n) (ha : ∀ t, Couples.Z A.cpl t s n a) :
    ∃ y, (homotopy (-n)).map (insert P R (stage F X s)) y = a := by
  apply (Couples.jk (C := A.cpl) (p := s) (n := n) a).mp
  have fg' : Module.Finite ℤ (A.cpl.D (s+1) (n+1)) := fg (s+1) (-(n+1))
  apply separate p.val 1
  · rw [pow_one,← map_nsmul]
    have hz : p.val • a = 0 := layerTorsion R h _ _ a
    rw [hz,map_zero]
  · intro k
    obtain ⟨t,ht⟩ := deep (s+1) (n+1) k
    rw [Nat.cast_succ] at ht
    obtain ⟨x,hx⟩ := ha t
    exact ht x _ hx

lemma denseOfDeep (S : Symbols A) (h : ModPrime p E) (fg : StagesFG F X)
    (deep : Deep A p) : Dense A.quot := by
  have van := adamsVanishes A.quot (finiteLayers h D fg)
  intro j
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, j = -n := ⟨-j,by omega⟩
  intro a ha s
  obtain ⟨x,hx,_⟩ := adamsClasses A.quot A.lim van (-n) a ha
  induction s with
  | zero =>
    have := adamsZero A.quot (-n)
    exact ⟨0,Subsingleton.elim _ _⟩
  | succ s ih =>
    obtain ⟨y,hy⟩ := ih
    let u := x - (homotopy (-n)).map A.lim.compare y
    have eu (l : ℕ) : (homotopy (-n)).map (A.res l) u =
        a l - (homotopy (-n)).map (A.quot.q l) y := by
      unfold u Data.res
      rw [map_sub,hx,← ConcreteCategory.comp_apply,← Functor.map_comp,A.lim.compatible]
    have hu : u ∈ filtration A.lim (-n) s := by
      change (homotopy (-n)).map (A.res s) u = 0
      rw [eu,hy,sub_self]
    obtain ⟨b,hb,hb'⟩ := S.representatives s n ⟨u,hu⟩
    obtain ⟨z,hz⟩ := permanentLift A h fg deep s n b hb'
    change (homotopy (-n)).map (A.quot.incl s) b = (homotopy (-n)).map (A.res (s+1)) u at hb
    erw [eu,← hz,← ConcreteCategory.comp_apply,← Functor.map_comp,A.quot.factor,Functor.map_comp,
      ConcreteCategory.comp_apply] at hb
    exact ⟨(homotopy (-n)).map (toInput D s) z + y, by erw [map_add,hb,sub_add_cancel]⟩

lemma finish (P : Presentation.{u}) (p : Nat.Primes) (X : Ho.{u}) (hin : Input P X)
    (control : ∀ {E : Ho.{u}} {R : StableRing P E}, ModPrime p E →
      ∀ {F : Fiber P R}, IsIso F.loc → ∀ {D : Resolution F X} (A : Data D),
        StagesFG F X ∧ Deep A p) :
    Bounds P X ∧ ∃ (W : Moore P p X) (N : AdamsCompletionSpec.Limit W), W.vanishes ∧
      ∀ (E : Ho.{u}) (R : StableRing P E), ModPrime p E →
        ∃ (F : Fiber P R) (_ : IsIso F.loc) (D : Resolution F X)
          (T : Quotients D) (L : Completion T) (a : N.target ≅ L.target),
          derivedVanishes T ∧ N.compare ≫ a.hom = L.compare ∧
            ∀ j : ℤ, Function.Bijective ((homotopy j).map a.hom) := by
  obtain ⟨hb,W,⟨N⟩,hv⟩ := moorePart P p X hin
  refine ⟨hb,W,N,hv,?_⟩
  intro E R h
  obtain ⟨F,i,D,_⟩ := Tower.unitResolution P R X
  obtain ⟨_,B,S,_⟩ := Tower.multiplicative F
  obtain ⟨fg,deep⟩ := control h i (B X D)
  exact ⟨F,i,D,(B X D).quot,comparisonOf _ W N h hb (finiteLayers h D fg)
    (denseOfDeep _ (S X D) h fg deep) (cofinalOfDeep _ deep)⟩

def Bounded (Y : Ho.{u}) (b : ℤ) : Prop :=
  (∀ j, Module.Finite ℤ (group Y j)) ∧ ∀ j, j < b → Subsingleton (group Y j)

lemma raised {Y Z C : Ho.{u}} {b : ℤ} (hy : Bounded Y b) (hz : Bounded Z b)
    {u : Y ⟶ Z} {v : Z ⟶ C} (t : Triangle P u v)
    (sur : Function.Surjective ((homotopy b).map u)) : Bounded C (b+1) := by
  constructor
  · intro j
    obtain ⟨l,rfl⟩ : ∃ l : ℤ, j = l+1 := ⟨j-1,by omega⟩
    obtain ⟨δ,ex,_⟩ := boundaryExact t l
    exact finiteExtension _ _ ex (hz.1 _) (hy.1 _)
  · intro j hj
    obtain ⟨l,rfl⟩ : ∃ l : ℤ, j = l+1 := ⟨j-1,by omega⟩
    obtain ⟨δ,ex,_⟩ := boundaryExact t l
    have := hy.2 l (by omega)
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,rfl⟩ := (ex x).mp (Subsingleton.elim _ _)
    apply (Adams.triangleExact t (l+1) _).mpr
    by_cases e : l+1 = b
    · subst b; exact sur y
    · have := hz.2 (l+1) (by omega)
      exact ⟨0,Subsingleton.elim _ _⟩

section Propagation
variable [Preadditive Ho.{u}]

def OneStep (F : Fiber P R) (p : Nat.Primes) : Prop :=
  ∀ (Y : Ho.{u}) (b : ℤ), Bounded Y b →
    Bounded (smash P F.I Y) b ∧
    ∃ (d : smash P F.I Y ⟶ Y) (u : Y ⟶ smash P F.I Y),
      Triangle P d (insert P R Y) ∧ u ≫ d = p.val • 𝟙 Y ∧
        Function.Surjective ((homotopy b).map u)

def Reaches (n : ℤ) (s t : ℕ) (y : group (stage F X s) (-n)) : Prop :=
  ∃ x, Couples.Down A.cpl n s ((s : ℤ)+t) x y

lemma reachesStep {n : ℤ} {s t : ℕ} {y : group (stage F X s) (-n)}
    (h : Reaches A n s (1+t) y) :
    ∃ z, Reaches A n (s+1) t z ∧
      (homotopy (-n)).map (step F X s (D.localStage s)) z = y := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,hz,eq⟩ := hx.unstep (by omega)
  refine ⟨z,?_,eq⟩
  unfold Reaches
  rw [show ((s+1 : ℕ) : ℤ) + (t : ℤ) = (s : ℤ) + (1+t : ℕ) by omega]
  exact ⟨x,hz⟩

/-- Move r steps down the tower. Lifting the scalar the other way gives
a map onto the bottom homotopy group, needed for the connectivity increase. -/
lemma block (one : OneStep F p) (n : ℤ) (s : ℕ) {Y : Ho.{u}} {b : ℤ}
    (hy : Bounded Y b) (m : stage F X s ⟶ Y) (r : ℕ) :
    ∃ (V : Ho.{u}) (u : Y ⟶ V) (v : V ⟶ Y) (m' : stage F X (s+r) ⟶ V),
      Bounded V b ∧ u ≫ v = p.val^r • 𝟙 Y ∧ Function.Surjective ((homotopy b).map u) ∧
      ∀ (t : ℕ) y, Reaches A n s (r+t) y → ∃ z, Reaches A n (s+r) t z ∧
        (homotopy (-n)).map (m' ≫ v) z = (homotopy (-n)).map m y := by
  induction r with
  | zero =>
    refine ⟨Y,𝟙 Y,𝟙 Y,m,hy,by simp,by rw [(homotopy b).map_id]; exact Function.surjective_id,?_⟩
    intro t y h
    rw [zero_add] at h
    exact ⟨y,h,by rw [Category.comp_id]; rfl⟩
  | succ r ih =>
    obtain ⟨V,u,v,m',hv,e,sur,h⟩ := ih
    obtain ⟨hc,d,w,tri,ew,sw⟩ := one V b hv
    have ext : TowerRealization.Extends P E (insert P R (stage F X (s+r))) := by
      letI := P.derived
      letI : MonObj E := R
      exact fun _ f => TowerRealization.extend E f
    obtain ⟨g,hg⟩ := ext _ (m' ≫ insert P R V)
    let i := step F X (s+r) (D.localStage _)
    obtain ⟨a,ha⟩ := TowerRealization.liftTriangle tri (i ≫ m') (by
      rw [Category.assoc,← hg,← Category.assoc,Tower.triangleZero (D.triangles _),zero_comp])
    refine ⟨_,u ≫ w,d ≫ v,a,hc,?_,?_,?_⟩
    · rw [Category.assoc,← Category.assoc w,ew,Preadditive.nsmul_comp,Category.id_comp,
        Preadditive.comp_nsmul,e,smul_smul,pow_succ']
    · rw [Functor.map_comp]
      exact sw.comp sur
    · intro t y hy'
      rw [Nat.add_assoc] at hy'
      obtain ⟨z,hz,ez⟩ := h (1+t) y hy'
      obtain ⟨q,hq,eq⟩ := reachesStep A hz
      refine ⟨q,hq,?_⟩
      erw [← Category.assoc,ha,Category.assoc,Functor.map_comp,ConcreteCategory.comp_apply,eq,ez]

lemma highZero (one : OneStep F p) (n : ℤ) {Z : Ho.{u}} (r : ℕ) (hz : p.val^r • 𝟙 Z = 0)
    (l : ℕ) (b : ℤ) (hl : -n < b + l) (s : ℕ) {Y : Ho.{u}}
    (hy : Bounded Y b) (m : stage F X s ⟶ Y) (g : Y ⟶ Z) :
    ∃ t, ∀ y, Reaches A n s t y → (homotopy (-n)).map (m ≫ g) y = 0 := by
  induction l generalizing b s Y with
  | zero =>
    have := hy.2 (-n) (by omega)
    exact ⟨0,fun y _ => by
      rw [Functor.map_comp,ConcreteCategory.comp_apply,Subsingleton.elim ((homotopy (-n)).map m y) 0,
        map_zero]⟩
  | succ l ih =>
    obtain ⟨V,u,v,a,hv,e,sur,h⟩ := block A one n s hy m r
    obtain ⟨C,c,tri⟩ := Tower.cofiber P u
    obtain ⟨d,hd⟩ := TowerRealization.extendTriangle tri (v ≫ g) (by
      rw [← Category.assoc,e,Preadditive.nsmul_comp,Category.id_comp]
      simpa only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] using
        congrArg (fun f => g ≫ f) hz)
    obtain ⟨t,ht⟩ := ih (b+1) (by omega) (s+r) (raised hy hv tri sur) (a ≫ c) d
    refine ⟨r+t,fun y hy' => ?_⟩
    obtain ⟨z,hz',ez⟩ := h t y hy'
    have he := ht z hz'
    rw [Category.assoc,hd,← Category.assoc,Functor.map_comp,ConcreteCategory.comp_apply,ez] at he
    rw [Functor.map_comp]
    exact he
end Propagation

lemma mooreTriangle (k : ℕ) : letI := W.add
    Triangle P (p.val ^ k • 𝟙 X) (W.q k) := by
  letI := W.add
  refine ⟨W.V,W.V,power W.f k,W.e,W.e,Iso.refl _,?_,Category.comp_id _⟩
  rw [W.represents,Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]

lemma killBoundary (k : ℕ) : letI := W.add
    p.val^k • bd W k = 0 := by
  letI := W.add
  induction k with
  | zero =>
    have tr := mooreTriangle W 0
    rw [pow_zero,one_smul] at tr
    have iz : IsIso (0 : W.obj 0 ⟶ W.obj 0) := by
      apply whitehead P
      intro j
      have := zeroOfId tr j
      exact Function.bijective_of_subsingleton _
    apply (cancel_epi (0 : W.obj 0 ⟶ W.obj 0)).mp
    rw [zero_comp,zero_comp]
  | succ k ih =>
    have h := congrArg (fun f => W.down k ≫ f) ih
    rw [Preadditive.comp_nsmul,bdStep,suspendedScalar,Preadditive.comp_nsmul,Category.comp_id,
      smul_smul,comp_zero] at h
    rw [pow_succ,h]

lemma killMoore (k : ℕ) : letI := W.add
    p.val^(k+k) • 𝟙 (W.obj k) = 0 := by
  letI := W.add
  have z := Tower.triangleZero (mooreTriangle W k)
  rw [Preadditive.nsmul_comp,Category.id_comp] at z
  obtain ⟨x,hx⟩ := bdFactor W k (p.val^k • 𝟙 _) (by
    rw [Preadditive.comp_nsmul,Category.comp_id,z])
  rw [pow_add,← smul_smul,← hx,← Preadditive.nsmul_comp,killBoundary,zero_comp]

lemma controlOfStep (one : ∀ [Preadditive Ho.{u}], OneStep F p)
    (b : ℤ) (hx : Bounded X b) : StagesFG F X ∧ Deep A p := by
  have hs (s : ℕ) : Bounded (stage F X s) b := by
    letI := Triangles.additive.{u}.choose
    letI : Preadditive Ho.{u} := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
    induction s with
    | zero => exact hx
    | succ s ih => exact (one _ _ ih).1
  refine ⟨fun s => (hs s).1,?_⟩
  intro s n k
  obtain ⟨U⟩ := moore P p (stage F X s)
  letI := U.add
  obtain ⟨t,ht⟩ := highZero A one n (k+k) (killMoore U k) (-n-b+1).toNat b
    (by omega) s (hs s) (𝟙 _) (U.q k)
  refine ⟨t,fun x y h => ?_⟩
  have he := ht y ⟨x,h⟩
  rw [Category.id_comp] at he
  obtain ⟨z,hz⟩ := (Adams.triangleExact (mooreTriangle U k) (-n) y).mp he
  exact ⟨z,(mapMultiple P _ _ _ z).symm.trans hz⟩

section ColimitTransfer
open Functor
def stableIso (P : Presentation.{u}) (j : ℤ) :
    P.comparison.inverse ⋙ groups j ≅ homotopy j := by
  let S := restriction ⋙ stableGroupFunctor.{u} j
  letI : Localization.Lifting orthQ orthWeak S (P.comparison.inverse ⋙ groups j) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ isoWhiskerRight P.restricts.some (groups j) ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft restriction (Triangles.πfac j)⟩
  letI : Localization.Lifting orthQ orthWeak S (homotopy j) :=
    ⟨Theories.homotopyOnRepresentative j⟩
  exact Localization.liftNatIso orthQ orthWeak S S _ _ (Iso.refl _)

lemma inputBounded (h : Bounds P X) : ∃ b, Bounded X b := by
  obtain ⟨fg,b,hb⟩ := h
  refine ⟨b,(fun j => finiteIso ((stableIso P j).app X) (fg j)),fun j hj => ?_⟩
  have : Subsingleton ((P.comparison.inverse ⋙ groups j).obj X) := hb j hj
  exact ((stableIso P j).app X).addCommGroupIsoToAddEquiv.surjective.subsingleton

def smashed (P : Presentation.{u}) (Y : Ho.{u}) (j : ℤ) :=
  letI := P.derived
  P.comparison.functor ⋙ tensorRight Y ⋙ homotopy j

lemma smashColimit (P : Presentation.{u}) (Y : Ho.{u})
    {K : ℕ ⥤ stableCategory.{u}} (c : Cocone K)
    (h : ∀ j, Nonempty (IsColimit ((groups j).mapCocone c))) (j : ℤ) :
    Nonempty (IsColimit ((smashed P Y j).mapCocone c)) := by
  letI := Triangles.additive.{u}.choose
  letI := P.model
  letI := P.strict
  letI := P.sym
  letI := TowerRealization.FilteredSmash.closedSmash P
  letI := P.closedCof
  letI := P.derived
  letI := P.braiding
  letI := P.descent
  let i : TelescopeSpec.J.{u} ≌ ℕ :=
    (show TelescopeSpec.J.{u} ≃o ℕ from ⟨Equiv.ulift,Iff.rfl⟩).equivalence
  let d := c.whisker i.functor
  have tel : TelescopeSpec.Tel _ d :=
    Telescope.ofPi (fun l => ⟨(h l).some.whiskerEquivalence i⟩)
  have ht := Telescope.smash P.d P.maps P.weak_eq P.cof_eq P.comparison.symm
    P.restricts Y _ d tel
  let e : (P.comparison.functor ⋙ tensorLeft Y ⋙ P.comparison.inverse) ⋙ groups j ≅
      smashed P Y j :=
    isoWhiskerLeft P.comparison.functor
      (isoWhiskerLeft (tensorLeft Y) (stableIso P j) ≪≫
        isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight Y) (homotopy j))
  refine ⟨IsColimit.ofWhiskerEquivalence i ?_⟩
  exact IsColimit.mapCoconeEquiv (c := d) e (Telescope.piColimit ht j).some
end ColimitTransfer

lemma cyclicMap {A B : AddCommGrpCat.{u}} (a : A ≃+ ℤ) (b : B ≃+ ZMod p.val)
    (f : A ⟶ B) (hf : f ≠ 0) :
    Function.Surjective f ∧ ∀ x : A, f x = 0 → ∃ y : A, p.val • y = x := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  let c := b (f (a.symm 1))
  have ev (n : ℤ) : b (f (a.symm n)) = (n : ZMod p.val) * c := by
    have e : a.symm n = n • a.symm 1 := by rw [← map_zsmul,zsmul_eq_mul,Int.cast_id,mul_one]
    rw [e,map_zsmul,map_zsmul,zsmul_eq_mul]
  have ne : c ≠ 0 := by
    intro h
    apply hf
    ext x
    obtain ⟨n,rfl⟩ := a.symm.surjective x
    apply b.injective
    change b (f (a.symm n)) = b 0
    rw [ev,h,mul_zero,map_zero]
  constructor
  · intro y
    obtain ⟨n,e⟩ := ZMod.intCast_surjective (b y / c)
    exact ⟨a.symm n,b.injective (by rw [ev,e,div_mul_cancel₀ _ ne])⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := a.symm.surjective x
    have eq := ev n
    rw [hx,map_zero,eq_comm] at eq
    obtain ⟨z,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp eq).resolve_right ne)
    exact ⟨a.symm z,by rw [← map_nsmul,nsmul_eq_mul]⟩

lemma spherePi (P : Presentation.{u}) (j : ℤ) :
    Nonempty (group (AdamsSpec.sphere P) j ≅ stablePi sphereSpectrum.{u} j) := by
  obtain ⟨S,hs,x,hx⟩ := Tower.sphereTests P 0
  obtain ⟨y,hy⟩ := TowerSpheres.unitTest P Tower.sphereTests
  obtain ⟨i,_⟩ := TowerSpheres.identify hy hx
  have r : stableGroup S j = stablePi sphereSpectrum j := by
    change stablePi S.obj _ = _
    rw [hs]
  exact ⟨(homotopy j).mapIso i ≪≫ (onSequential P j).app _ ≪≫ eqToIso r⟩

lemma unitNonzero [Preadditive Ho.{u}] (R : StableRing P E) (h : ModPrime p E) :
    (homotopy 0).map (AdamsSpec.unit P R) ≠ 0 := by
  letI := P.derived
  letI : MonObj E := R
  have := piAdditive P 0
  intro hz
  obtain ⟨x,hx⟩ := TowerSpheres.unitTest P Tower.sphereTests
  have he : AdamsSpec.unit P R = 0 := by
    apply (hx E).1
    change (homotopy 0).map (AdamsSpec.unit P R) x = (homotopy 0).map 0 x
    rw [hz,(homotopy 0).map_zero]
  have ht := rightAdditive P E
  have idz : 𝟙 E = 0 := by
    have hu : (tensorRight E).map (AdamsSpec.unit P R) ≫ MonObj.mul = (λ_ E).hom :=
      MonObj.one_mul E
    rw [he,(tensorRight E).map_zero,zero_comp] at hu
    rw [← (λ_ E).inv_hom_id,← hu,comp_zero]
  letI : Fact p.val.Prime := ⟨p.property⟩
  let b := h.1.some
  have hh := congrArg (homotopy 0).map idz
  rw [(homotopy 0).map_id,(homotopy 0).map_zero] at hh
  have e : b.symm 1 = 0 := ConcreteCategory.congr_hom hh (b.symm 1)
  exact one_ne_zero (b.symm.injective (e.trans (map_zero b.symm).symm))

lemma unitFiber [Preadditive Ho.{u}] (F : Fiber P R) [IsIso F.loc] (h : ModPrime p E) :
    Bounded F.I 0 ∧ ∃ a : AdamsSpec.sphere P ⟶ F.I,
      a ≫ F.i ≫ inv F.loc = p.val • 𝟙 _ ∧ Function.Surjective ((homotopy 0).map a) := by
  let u := AdamsSpec.unit P R
  let i := F.i ≫ inv F.loc
  have tri : Triangle P i u := Tower.triangleIso (Iso.refl _) (asIso F.loc) (Iso.refl _)
    (by simp [i]) (by simpa [u] using F.extendsUnit.symm) F.fiber
  let a := (spherePi P 0).some.addCommGroupIsoToAddEquiv.trans sphereDegree.{u}.2.choose
  obtain ⟨sur,ker⟩ := cyclicMap a h.1.some ((homotopy 0).map u) (unitNonzero R h)
  constructor
  · constructor
    · intro j
      obtain ⟨δ,_,ex⟩ := boundaryExact tri j
      have hf : Finite (group E (j+1)) := by
        by_cases e : j+1 = 0
        · rw [e]
          haveI : NeZero p.val := ⟨p.property.ne_zero⟩
          exact Finite.of_injective _ h.1.some.injective
        · have := h.2 _ e
          infer_instance
      exact finiteExtension _ _ ex (by infer_instance)
        (finiteIso (spherePi P j).some.symm (stableSphere serre j))
    · intro j hj
      have hn : Subsingleton (group (AdamsSpec.sphere P) j) := by
        have := sphereDegree.{u}.1 j hj
        exact (spherePi P j).some.addCommGroupIsoToAddEquiv.injective.subsingleton
      apply Function.Injective.subsingleton (f := (homotopy j).map i)
      apply injectiveFiber tri
      by_cases e : j+1 = 0
      · rw [e]; exact sur
      · have := h.2 _ e
        exact Function.surjective_to_subsingleton _
  · have hu : p.val • u = 0 := by
      obtain ⟨x,hx⟩ := TowerSpheres.unitTest P Tower.sphereTests
      have := piAdditive P 0
      apply (hx E).1
      change (homotopy 0).map (p.val • u) x = (homotopy 0).map 0 x
      rw [(homotopy 0).map_nsmul,(homotopy 0).map_zero]
      change p.val • (homotopy 0).map u x = 0
      apply h.1.some.injective
      rw [map_nsmul,map_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    obtain ⟨w,hw⟩ := TowerRealization.liftTriangle tri (p.val • 𝟙 _)
      (by rw [Preadditive.nsmul_comp,Category.id_comp,hu])
    refine ⟨w,hw,fun y => ?_⟩
    obtain ⟨z,hz⟩ := ker ((homotopy 0).map i y) ((Adams.triangleExact tri 0 _).mpr ⟨y,rfl⟩)
    have := h.2 (0+1) (by omega)
    refine ⟨z,injectiveFiber tri 0 (Function.surjective_to_subsingleton _) ?_⟩
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,hw,mapMultiple P,hz]
lemma expandArrow {U V : stableCategory.{u}} {a : U ⟶ V} (g : Good 1 a) (fv : FG V) :
    ∃ (K : ℕ ⥤ stableCategory.{u}) (c : Cocone K) (i : U ≅ K.obj 0) (v : c.pt ≅ V),
      i.hom ≫ c.ι.app 0 ≫ v.hom = a ∧
      (∀ n : ℕ, Layer (n+1 : ℕ) (K.map (homOfLE (Nat.le_succ n)))) ∧
      ∀ j : ℤ, Nonempty (IsColimit ((groups j).mapCocone c)) := by
  have next (n : ℕ) (x : Stage V (n+1)) :
      ∃ (y : Stage V (n+1+1)) (i : x.src ⟶ y.src), Layer (n+1 : ℕ) i ∧ i ≫ y.map = x.map := by
    obtain ⟨Z,i,m,hi,e,hm⟩ := nextStage serre fv x.good
    exact ⟨⟨Z,m,hm⟩,i,hi,e⟩
  choose y i hy using next
  let x : ∀ n : ℕ, Stage V (n+1) := Nat.rec (motive := fun n => Stage V (n+1)) ⟨U,a,g⟩ y
  let K := Functor.ofSequence (X := fun n => (x n).src) (fun n => i n (x n))
  have sq (n : ℕ) : K.map (homOfLE (Nat.le_succ n)) ≫ (x (n+1)).map = (x n).map := by
    unfold K
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (hy n (x n)).2
  let c : Cocone K := ⟨V,NatTrans.ofSequence (F := K) (G := (Functor.const ℕ).obj V)
      (fun n => (x n).map) (fun n => by rw [sq]; exact (Category.comp_id _).symm)⟩
  refine ⟨K,c,Iso.refl _,Iso.refl _,?_,?_,?_⟩
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · intro n
    unfold K
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (hy n (x n)).1
  · intro j
    apply eventualColimit _ (j.toNat+2)
    intro n hn
    exact ⟨(x n).good.2.2 j (by omega),(x n).good.2.1 j (by omega)⟩

lemma sphereSmash (P : Presentation.{u}) (Y : Ho.{u}) (n : ℕ)
    {U : stableCategory.{u}} (hs : ShiftedSphere n U) (j : ℤ) :
    Nonempty ((smashed P Y j).obj U ≅ group Y (j-n)) := by
  letI := P.derived
  obtain ⟨S⟩ := TowerSpheres.sphereSystems P Tower.sphereTests (fun h y => Tower.smashTriangle h y)
  have aux (m : ℕ) (l : ℤ) : Nonempty (group (S.S m ⊗ Y) l ≅ group Y (l-m)) := by
    induction m generalizing l with
    | zero =>
      rw [Nat.cast_zero,sub_zero]
      exact ⟨(homotopy l).mapIso (tensorIso S.zero (Iso.refl _) ≪≫ λ_ Y)⟩
    | succ m ih =>
      let e := tensorIso (S.split 1 m (m+1 : ℕ) (by omega)) (Iso.refl Y) ≪≫ α_ _ _ _
      let a := (S.cal.shift (l-1)).app (S.S m ⊗ Y)
      have h : Nonempty (group (S.S (m+1 : ℕ) ⊗ Y) (l-1+1) ≅ group Y (l-1-m)) :=
        ⟨(homotopy _).mapIso e ≪≫ a.symm ≪≫ (ih _).some⟩
      rw [sub_add_cancel,show l-1-(m : ℤ) = l-(m+1 : ℕ) by omega] at h
      exact h
  obtain ⟨B,hB,⟨i⟩⟩ := hs
  obtain ⟨C,hC,x,hx⟩ := Tower.sphereTests P n
  have e : B = C := by
    have eq := hB.trans hC.symm
    cases B; cases C
    dsimp only at eq
    cases eq; rfl
  subst C
  obtain ⟨r,_⟩ := TowerSpheres.identify hx (S.universal n)
  exact ⟨(smashed P Y j).mapIso i ≪≫ (homotopy j).mapIso (tensorIso r (Iso.refl Y)) ≪≫
    (aux n j).some⟩

lemma layerBounded {Y : Ho.{u}} {b : ℤ} (hy : Bounded Y b)
    {U V : stableCategory.{u}} {f : U ⟶ V} {n : ℕ} (hl : Layer (n+1 : ℕ) f)
    (P : Presentation.{u}) (j : ℤ) :
    (Module.Finite ℤ ((smashed P Y j).obj U) → Module.Finite ℤ ((smashed P Y j).obj V)) ∧
    (j ≤ b+n → Function.Surjective ((smashed P Y j).map f)) := by
  induction hl with
  | iso i =>
    exact ⟨finiteIso ((smashed P Y j).mapIso i),fun _ =>
      ((smashed P Y j).mapIso i).addCommGroupIsoToAddEquiv.surjective⟩
  | comp _ _ ih ik =>
    refine ⟨fun h => ik.1 (ih.1 h),fun w => ?_⟩
    rw [Functor.map_comp]
    exact (ik.2 w).comp (ih.2 w)
  | @cell A B g hs =>
    rw [Nat.cast_succ,add_sub_cancel_right] at hs
    have tri : Triangle P ((seq P).map g) ((seq P).map (convenientCofiberInclusion g)) :=
      ⟨A,B,g,Iso.refl _,Iso.refl _,Iso.refl _,by simp,by simp⟩
    obtain ⟨l,rfl⟩ : ∃ l : ℤ, j = l+1 := ⟨j-1,by omega⟩
    obtain ⟨δ,ex,_⟩ := boundaryExact (Tower.smashTriangle tri Y) l
    let i := (sphereSmash P Y n hs l).some
    constructor
    · intro fg
      exact finiteExtension _ _ ex fg (finiteIso i.symm (hy.1 _))
    · intro h y
      have := hy.2 (l-n) (by omega)
      have hz : Subsingleton (group (smash P ((seq P).obj A) Y) l) :=
        i.addCommGroupIsoToAddEquiv.injective.subsingleton
      exact (ex y).mp (hz.elim _ _)

lemma firstSurj {K : ℕ ⥤ AddCommGrpCat.{u}} (c : Cocone K) (col : IsColimit c)
    (h : ∀ n : ℕ, Function.Surjective (K.map (homOfLE (Nat.le_succ n)))) :
    Function.Surjective (c.ι.app 0) := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u} _
  have step (n : ℕ) (x : K.obj n) : ∃ y, c.ι.app 0 y = c.ι.app n x := by
    induction n with
    | zero => exact ⟨x,rfl⟩
    | succ n ih =>
      obtain ⟨z,rfl⟩ := h n x
      obtain ⟨y,hy⟩ := ih z
      exact ⟨y,hy.trans (ConcreteCategory.congr_hom (c.w _) z).symm⟩
  intro x
  obtain ⟨n,_,y,rfl⟩ := Concrete.exists_hom_ι_eq_of_isColimit K col x 0
  exact step n y

lemma arrowBound {Y : Ho.{u}} {b : ℤ} (hy : Bounded Y b) (P : Presentation.{u})
    {U V : stableCategory.{u}} {a : U ⟶ V} (g : Good 1 a) (fv : FG V) (j : ℤ)
    (h0 : Module.Finite ℤ ((smashed P Y j).obj U)) :
    Module.Finite ℤ ((smashed P Y j).obj V) ∧
    (j ≤ b → Function.Surjective ((smashed P Y j).map a)) := by
  obtain ⟨K,c,i,v,e,hl,h⟩ := expandArrow g fv
  let H := smashed P Y j
  let L := K ⋙ H
  have hc : IsColimit (H.mapCocone c) := (smashColimit P Y c h j).some
  constructor
  · have fg (n : ℕ) : Module.Finite ℤ (L.obj n) := by
      induction n with
      | zero => exact finiteIso (H.mapIso i) h0
      | succ n ih => exact (layerBounded hy (hl n) P j).1 ih
    exact finiteIso (H.mapIso v) (finiteLimit L hc (j-b).toNat (fg _)
      (fun n hn => (layerBounded hy (hl n) P j).2 (by omega)))
  · intro hj
    have hs := firstSurj _ hc (fun n => (layerBounded hy (hl n) P j).2 (by omega))
    rw [← e,Functor.map_comp,Functor.map_comp]
    exact (H.mapIso v).addCommGroupIsoToAddEquiv.surjective.comp
      (hs.comp (H.mapIso i).addCommGroupIsoToAddEquiv.surjective)

lemma stableFG {Y : Ho.{u}} {b : ℤ} (hy : Bounded Y b) (P : Presentation.{u}) :
    FG (P.comparison.inverse.obj Y) :=
  fun j => finiteIso ((stableIso P j).app Y).symm (hy.1 j)

lemma goodArrow {V : Ho.{u}} (P : Presentation.{u}) (hv : Bounded V 0)
    {a : AdamsSpec.sphere P ⟶ V} (ha : Function.Surjective ((homotopy 0).map a)) :
    Good 1 (P.comparison.inverse.map a) := by
  have negative' (j : ℤ) (hj : j < 0) :
      Subsingleton ((groups j).obj (P.comparison.inverse.obj (AdamsSpec.sphere P))) := by
    have := sphereDegree.{u}.1 j hj
    exact (((stableIso P j).app _ ≪≫ (spherePi P j).some).addCommGroupIsoToAddEquiv.injective).subsingleton
  refine ⟨?_,?_,?_⟩
  · intro j
    exact finiteIso ((stableIso P j).app _ ≪≫ (spherePi P j).some).symm (stableSphere serre j)
  · intro j hj
    by_cases h : j = 0
    · subst j
      let e := stableIso P 0
      change Function.Surjective ((P.comparison.inverse ⋙ groups 0).map a)
      intro y
      obtain ⟨x,hx⟩ := ha (e.hom.app V y)
      obtain ⟨z,rfl⟩ := (e.app (AdamsSpec.sphere P)).addCommGroupIsoToAddEquiv.surjective x
      refine ⟨z,(e.app V).addCommGroupIsoToAddEquiv.injective ?_⟩
      exact (ConcreteCategory.congr_hom (e.hom.naturality a) z).trans hx
    · have := hv.2 j (by omega)
      have : Subsingleton ((groups j).obj (P.comparison.inverse.obj V)) :=
        ((stableIso P j).app V).addCommGroupIsoToAddEquiv.injective.subsingleton
      exact Function.surjective_to_subsingleton _
  · intro j hj
    have := negative' j (by omega)
    exact Function.injective_of_subsingleton _

lemma smashArrow {Y V : Ho.{u}} (P : Presentation.{u}) {b : ℤ} (hy : Bounded Y b)
    (hv : Bounded V 0) {a : AdamsSpec.sphere P ⟶ V}
    (ha : Function.Surjective ((homotopy 0).map a)) :
    Bounded (smash P V Y) b ∧ Function.Surjective ((homotopy b).map (right P a Y)) := by
  letI := P.derived
  have aux (j : ℤ) : Module.Finite ℤ (group (smash P V Y) j) ∧
      (j ≤ b → Function.Surjective ((homotopy j).map (right P a Y))) := by
    let H := tensorRight Y ⋙ homotopy j
    let e (W : Ho.{u}) := H.mapIso (P.comparison.counitIso.app W)
    obtain ⟨fg,hs⟩ := arrowBound hy P (goodArrow P hv ha) (stableFG hv P) j
      (finiteIso ((e (AdamsSpec.sphere P)) ≪≫ (homotopy j).mapIso (λ_ Y)).symm (hy.1 j))
    refine ⟨finiteIso (e V) fg,fun hj => ?_⟩
    have s : Function.Surjective (H.map ((P.comparison.inverse ⋙ P.comparison.functor).map a) ≫
        H.map (P.comparison.counitIso.hom.app V)) :=
      (e V).addCommGroupIsoToAddEquiv.surjective.comp (hs hj)
    rw [← H.map_comp,P.comparison.counitIso.hom.naturality,H.map_comp] at s
    intro y
    obtain ⟨x,rfl⟩ := s y
    exact ⟨_,rfl⟩
  refine ⟨⟨fun j => (aux j).1,fun j hj => ?_⟩,(aux b).2 le_rfl⟩
  have := hy.2 j hj
  have : Subsingleton (group (smash P (AdamsSpec.sphere P) Y) j) :=
    ((homotopy j).mapIso (λ_ Y)).addCommGroupIsoToAddEquiv.injective.subsingleton
  exact (aux j).2 hj.le |>.subsingleton

lemma oneStep [Preadditive Ho.{u}] (F : Fiber P R) [IsIso F.loc] (h : ModPrime p E) :
    OneStep F p := by
  letI := P.derived
  obtain ⟨hi,a,ha,sur⟩ := unitFiber F h
  intro Y b hy
  obtain ⟨hb,hs⟩ := smashArrow P hy hi sur
  have : IsIso (right P F.loc Y) := inferInstanceAs (IsIso (F.loc ▷ Y))
  obtain ⟨D⟩ := Tower.resolution F Y this
  refine ⟨hb,step F Y 0 (D.localStage 0),(λ_ Y).inv ≫ right P a Y,D.triangles 0,?_,?_⟩
  · let H := tensorRight Y
    have : H.Additive := rightAdditive P Y
    change ((λ_ Y).inv ≫ H.map a) ≫ H.map F.i ≫ inv (H.map F.loc) ≫ (λ_ Y).hom = _
    rw [Category.assoc,← H.map_inv,← Category.assoc (H.map F.i),← H.map_comp,
      ← Category.assoc (H.map a),← H.map_comp,ha,H.map_nsmul,H.map_id,
      Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,Iso.inv_hom_id]
  · rw [Functor.map_comp]
    exact hs.comp (((homotopy b).mapIso (λ_ Y).symm).addCommGroupIsoToAddEquiv.surjective)

theorem result : AdamsCompletionSpec.result.{u} := by
  intro P p X h
  obtain ⟨b,hb⟩ := inputBounded (bounds h)
  apply finish P p X h
  intro E R he F i D A
  exact controlOfStep A (by intro; exact oneStep F he) b hb
end IndexGeometry.TOP05.AdamsCompletion

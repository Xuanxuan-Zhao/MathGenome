import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHom
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Adjunction.Unique
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RegularTraceUnit
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ClosedCoinduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ClosedDerivedPullback
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry
open SchemeFoundations.LineBundleSpecs
open Scheme.Modules
open GeoVolumeTwo.ClosedCoinduction
open Specs.SchemeFoundations.LocallyFreeDualTensorHom (tensorLeft)
universe u
noncomputable section
namespace GeoVolumeTwo.RegularEvaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  {D : Z.Modules} {N : X.Modules} {U : X.Opens}

/-- Every subopen in the source is cut out inside the given ambient open. -/
lemma liftOpen {W : Z.Opens} (h : W ≤ i ⁻¹ᵁ U) :
    ∃ V : X.Opens, V ≤ U ∧ i ⁻¹ᵁ V = W := by
  obtain ⟨S,hS,e⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
  let A : X.Opens := ⟨S,hS⟩
  have he : i ⁻¹ᵁ A = W := SetLike.ext' e
  exact ⟨A ⊓ U,inf_le_right,show (i ⁻¹ᵁ A) ⊓ (i ⁻¹ᵁ U) = W by rw [he, inf_eq_left.mpr h]⟩

section
variable {Y : Scheme.{u}} {A B : Y.Modules} {T V W : Y.Opens}

abbrev atOpen (f : HomOn A B T) (h : V ≤ T) (a : Γ(A,V)) :=
  f.val.apply (Over.mk (homOfLE h)) a

lemma atOpen_nat (f : HomOn A B T) (h : V ≤ T) (k : W ≤ V) (a : Γ(A,V)) :
    rest B k (atOpen f h a) = atOpen f (k.trans h) (rest A k a) := by
  let j : Over.mk (homOfLE (k.trans h)) ⟶ Over.mk (homOfLE h) :=
    Over.homMk (homOfLE k)
  exact (NatTrans.naturality_apply f.val j.op a).symm

lemma atOpen_ext {f g : HomOn A B T}
    (h : ∀ V (k : V ≤ T) (a : Γ(A,V)), atOpen f k a = atOpen g k a) : f = g := by
  apply Subtype.ext
  ext V a
  exact h V.unop.left V.unop.hom.le a

def makeHom (p : ∀ V : Y.Opens, V ≤ T → Γ(A,V) → Γ(B,V))
    (ha : ∀ V h a b, p V h (a+b) = p V h a + p V h b)
    (hs : ∀ V h (r : Γ(Y,V)) a, p V h (r • a) = r • p V h a)
    (hn : ∀ V h W (k : W ≤ V) a, rest B k (p V h a) =
      p W (k.trans h) (rest A k a)) : HomOn A B T :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (p V.unop.left V.unop.hom.le) (ha _ _))
     naturality := by
       intro V W j
       ext a
       exact (hn _ V.unop.hom.le _ j.unop.left.le a).symm },
    fun V => hs _ V.hom.le⟩
end

variable {i}
abbrev Ambient (i : Z ⟶ X) (D : Z.Modules) (N : X.Modules) (U : X.Opens) :=
  HomOn ((pushforward i).obj D) N U

def localValue (f : Ambient i D N U) {V : X.Opens} (h : V ≤ U) (x : Γ(D,i ⁻¹ᵁ V)) :
    LocalHom i N V :=
  ⟨fun T k a => atOpen f (k.down.trans h) (a • rest D (pre i k.down) x), by
    refine ⟨?_,?_,?_⟩
    · intro T k a b
      dsimp only
      rw [add_smul]
      exact map_add _ _ _
    · intro T k r a
      dsimp only
      rw [mul_smul]
      exact f.map_smul (Over.mk (homOfLE (k.down.trans h))) r _
    · intro T k W l e a
      dsimp only
      rw [atOpen_nat]
      change atOpen f (l.down.trans h) (rest D (pre i e) (a • rest D (pre i k.down) x)) = _
      rw [Scheme.Modules.map_smul, mc]
      ⟩

lemma test_ext {W : Z.Opens} (h : W ≤ i ⁻¹ᵁ U) {s t : Sec i N W}
    (e : ∀ T, T ≤ U → ∀ k : i ⁻¹ᵁ T ≤ W, ∀ a, val s T k a = val t T k a) : s = t := by
  obtain ⟨V,k,rfl⟩ := liftOpen i h
  apply (compareEquiv i N V).injective
  exact ClosedCoinduction.ext fun T l => e T (l.trans k) (pre i l)

lemma existsLift (f : Ambient i D N U) {W : Z.Opens} (h : W ≤ i ⁻¹ᵁ U)
    (x : Γ(D,W)) : ∃ s : Sec i N W, ∀ T (l : T ≤ U) (k : i ⁻¹ᵁ T ≤ W) a,
      val s T k a = atOpen f l (a • rest D k x) := by
  obtain ⟨V,j,rfl⟩ := liftOpen i h
  let s := (compareEquiv i N V).symm (localValue f j x)
  refine ⟨s,fun T l k a => ?_⟩
  let e : LocalHom i N T := compareEquiv i N T (cut k s)
  let b := localValue f l (rest D k x)
  have eq : e = b := by
    apply ClosedCoinduction.ext
    intro A m r
    apply N.isSheaf.section_ext
    intro y hy
    by_cases p : y ∈ Set.range i
    · obtain ⟨z,rfl⟩ := p
      let C := A ⊓ V
      have n : C ≤ A := inf_le_left
      have q : C ≤ V := inf_le_right
      refine ⟨C,n,⟨hy,k (show z ∈ i ⁻¹ᵁ T from m hy)⟩,?_⟩
      change rest N n _ = rest N n _
      rw [compat e m (n.trans m), compat b m (n.trans m)]
      have eqs : compareEquiv i N V s = localValue f j x := AddEquiv.apply_symm_apply _ _
      have eqc := congrArg (fun t : LocalHom i N V => val t C q (res (pre i n) r)) eqs
      refine eqc.trans ?_
      change atOpen f (q.trans j) (_ • rest D (pre i q) x) =
        atOpen f _ (_ • rest D (pre i (n.trans m)) (rest D k x))
      rw [mc]
    · let C := A ⊓ (⟨(Set.range i)ᶜ,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩ : X.Opens)
      have n : C ≤ A := inf_le_left
      have v : i ⁻¹ᵁ C ≤ ⊥ := fun y hy => (hy.2 ⟨y,rfl⟩).elim
      refine ⟨C,n,⟨hy,p⟩,?_⟩
      change rest N n _ = rest N n _
      rw [compat e m (n.trans m), compat b m (n.trans m), zeroAway e _ v, zeroAway b _ v]
  have he := congrArg (fun t : LocalHom i N T => val t T le_rfl a) eq
  change val s T k a = atOpen f l (a • rest D (pre i (le_refl T)) (rest D k x)) at he
  rwa [mc] at he

def upValue (f : Ambient i D N U) {W : Z.Opens} (h : W ≤ i ⁻¹ᵁ U)
    (x : Γ(D,W)) : Sec i N W := (existsLift f h x).choose

lemma upValue_val (f : Ambient i D N U) {W : Z.Opens} (h : W ≤ i ⁻¹ᵁ U)
    (x : Γ(D,W)) (T) (l : T ≤ U) (k : i ⁻¹ᵁ T ≤ W) (a) :
    val (upValue f h x) T k a = atOpen f l (a • rest D k x) :=
  (existsLift f h x).choose_spec T l k a

abbrev Inside (i : Z ⟶ X) [IsClosedImmersion i] (D : Z.Modules) (N : X.Modules) (U : X.Opens) :=
  HomOn D ((H i).obj N) (i ⁻¹ᵁ U)

def up (f : Ambient i D N U) : Inside i D N U :=
  makeHom (fun _ h x => upValue f h x)
    (fun W h x y => test_ext h fun T l k a => by
      change val (upValue f h (x+y)) T k a =
        val (upValue f h x) T k a + val (upValue f h y) T k a
      rw [upValue_val _ _ _ _ l,upValue_val _ _ _ _ l,upValue_val _ _ _ _ l,
        map_add,smul_add]
      exact map_add _ _ _)
    (fun W h r x => test_ext h fun T l k a => by
      change val (upValue f h (r • x)) T k a = val (upValue f h x) T k (a * res k r)
      rw [upValue_val _ _ _ _ l,upValue_val _ _ _ _ l,Scheme.Modules.map_smul,mul_smul]
)
    (fun W h V j x => test_ext (j.trans h) fun T l k a => by
      change val (upValue f h x) T (k.trans j) a =
        val (upValue f (j.trans h) (rest D j x)) T k a
      rw [upValue_val _ _ _ _ l,upValue_val _ _ _ _ l,mc])

def down (f : Inside i D N U) : Ambient i D N U :=
  makeHom (fun V k x => (eval i N).app V (atOpen f (pre i k) x))
    (fun V k x y => by unfold atOpen AdditiveHomOn.apply; rw [map_add,map_add])
    (fun V k r x => by
      change (eval i N).app V (atOpen f (pre i k) (i.app V r • (show Γ(D,i ⁻¹ᵁ V) from x))) = _
      unfold atOpen
      rw [HomOn.map_smul]
      exact (eval i N).app_smul r _)
    (fun V k T j x => by
      rw [natApp]
      change (eval i N).app T (rest ((H i).obj N) (pre i j) (atOpen f (pre i k) x)) = _
      rw [atOpen_nat]
      rfl)

lemma down_up (f : Ambient i D N U) : down (up f) = f := by
  apply atOpen_ext
  intro T k x
  change val (upValue f (pre i k) x) T le_rfl 1 = _
  rw [upValue_val _ _ _ _ k,one_smul]
  have hh (a : Γ(D,i ⁻¹ᵁ T)) : rest D (le_refl _) a = a := by simp [rest]
  rw [hh]

lemma up_down (f : Inside i D N U) : up (down f) = f := by
  apply atOpen_ext
  intro W h x
  apply test_ext h
  intro T l k a
  change val (upValue (down f) h x) T k a = val (atOpen f h x : Sec i N W) T k a
  rw [upValue_val _ _ _ _ l, ← evalMul]
  change (eval i N).app T (atOpen f (pre i l) (a • rest D k x)) =
    (eval i N).app T (a • rest ((H i).obj N) k (atOpen f h x))
  rw [atOpen_nat]
  exact congrArg ((eval i N).app T) (f.map_smul (Over.mk (homOfLE (pre i l))) a _)

open private homPresheafIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private tensorRight tensorHomAdj tensorSymmetry_natural from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
open private homAddPresheaf_isSheaf from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open SchemeFoundations.FiniteLocallyFreeDualTensorSpecs

def raw {Y : Scheme.{u}} (A : Y.Modules) : Y.Modules ⥤ Y.Modules where
  obj B := ⟨homPresheaf A B, homAddPresheaf_isSheaf A B⟩
  map g := ⟨mapHomPresheaf (𝟙 A) g⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def rawIso {Y : Scheme.{u}} (A : Y.Modules) : raw A ≅ internalHomFunctor A :=
  NatIso.ofComponents (fun B =>
    (SheafOfModules.fullyFaithfulForget Y.ringCatSheaf).preimageIso (homPresheafIso A B))
    (by
      intro B C g
      ext U x
      exact (SchemeFoundations.FiniteLocallyFreeDualTensor.mapInternalHom_section
        (𝟙 A) g U x).symm)

variable (i D N)
def descent : (pushforward i).obj ((raw D).obj ((H i).obj N)) ⟶
    (raw ((pushforward i).obj D)).obj N :=
  morph (fun _ f => down (i := i) (D := D) (N := N) f)
    (fun U f g => by
      apply atOpen_ext
      intro V k x
      exact (ConcreteCategory.hom ((eval i N).app V)).map_add _ _)
    (fun U r f => by
      apply atOpen_ext
      intro V k x
      let t : Γ((H i).obj N,i ⁻¹ᵁ V) := atOpen (show Inside i D N U from f) (pre i k) x
      change (eval i N).app V (res (pre i k) (i.app U r) • t) =
        res k r • (eval i N).app V t
      have e : res (pre i k) (i.app U r) = i.app V (res k r) :=
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (i.naturality (homOfLE k).op).symm) r
      rw [e]
      exact (eval i N).app_smul _ _)
    (fun U V e f => by
      apply atOpen_ext
      intro W k x
      rfl)

instance descent_iso : IsIso (descent i D N) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (show Inside i D N U ≃ Ambient i D N U from
    ⟨down,up,up_down,down_up⟩).bijective

def descentIso : H i ⋙ raw D ⋙ pushforward i ≅ raw ((pushforward i).obj D) :=
  NatIso.ofComponents (fun N => asIso (descent i D N)) (by
    intro N M g
    ext U x
    apply atOpen_ext
    intro V k y
    let t : Γ((H i).obj N,i ⁻¹ᵁ V) := atOpen (show Inside i D N U from x) (pre i k) y
    exact congrArg (fun h => Scheme.Modules.Hom.app h V t) ((adj i).counit.naturality g))

def tensorAdj {Y : Scheme.{u}} (A : Y.Modules) : tensorLeft A ⊣ raw A :=
  ((tensorHomAdj A).ofNatIsoRight (rawIso A).symm).ofNatIsoLeft
    (NatIso.ofComponents (fun M => SchemeFoundations.LineBundles.tensorSymmetry M A)
      (fun {_ _} f => tensorSymmetry_natural f (𝟙 A)))

/-- The projection formula for arbitrary module sheaves and a closed immersion. -/
def projection :
    pullback i ⋙ tensorLeft D ⋙ pushforward i ≅ tensorLeft ((pushforward i).obj D) :=
  let a := (pullbackPushforwardAdjunction i).comp ((tensorAdj D).comp (adj i))
  (a.ofNatIsoRight (descentIso i D)).leftAdjointUniq (tensorAdj _)

open DerivedCategory ClosedDerivedPullback
open CategoryTheory.Functor

theorem tensorAdditive {Y : Scheme.{u}} (A : Y.Modules) : (tensorLeft A).Additive := by
  have := (tensorAdj A).isLeftAdjoint
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft A)
  exact Functor.additive_of_preservesBinaryBiproducts _

variable [PreservesFiniteColimits (pushforward i)]
  [(tensorLeft D).Additive] [PreservesFiniteLimits (tensorLeft D)]
  [PreservesFiniteColimits (tensorLeft D)]
  {P R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
  (a : P ⊣ (pushforward i).mapDerivedCategory)

abbrev resolvedTensor {Y : Scheme.{u}} (A : Y.Modules) :=
  letI := tensorAdditive A
  resolution (generator Y) ⋙ (tensorLeft A).mapHomologicalComplex (.up ℤ) ⋙ Q

/-- For any exact twist the pushed derived pullback is computed by tensoring
the ambient resolution with the pushed coefficient. The shift is cohomological. -/
def derivedProjection (n : ℤ) :
    Q ⋙ (P ⋙ (tensorLeft D).mapDerivedCategory ⋙ shiftFunctor _ n) ⋙
      (pushforward i).mapDerivedCategory ≅
    resolvedTensor ((pushforward i).obj D) ⋙ shiftFunctor _ n := by
  let F := (pushforward i).mapDerivedCategory
  let T := (tensorLeft D).mapDerivedCategory
  let B := resolution (generator X)
  let G := pullComplex i
  let J := (tensorLeft D).mapHomologicalComplex (.up ℤ)
  let S := (pushforward i).mapHomologicalComplex (.up ℤ)
  letI := tensorAdditive ((pushforward i).obj D)
  let W := (tensorLeft ((pushforward i).obj D)).mapHomologicalComplex (.up ℤ)
  let e : G ⋙ J ⋙ S ≅ W :=
    isoWhiskerLeft G (mapHomologicalComplexCompIso
      (Iso.refl (tensorLeft D ⋙ pushforward i)) (.up ℤ)) ≪≫
      mapHomologicalComplexCompIso (projection i D) (.up ℤ)
  let b : Q ⋙ P ⋙ T ⋙ F ≅ B ⋙ W ⋙ Q :=
    isoWhiskerRight (resolutionComparison i a) (T ⋙ F) ≪≫
    isoWhiskerLeft (B ⋙ G) (isoWhiskerRight (tensorLeft D).mapDerivedCategoryFactors F) ≪≫
    isoWhiskerLeft (B ⋙ G ⋙ J) (pushforward i).mapDerivedCategoryFactors ≪≫
    isoWhiskerLeft B (isoWhiskerRight e Q)
  exact isoWhiskerLeft (Q ⋙ P ⋙ T) (F.commShiftIso n) ≪≫
    isoWhiskerRight b (shiftFunctor _ n)

section TermLifting
open ZeroObject
open HomologicalComplex CochainComplex
variable {C : Type (u+1)} [Category.{u} C] [Abelian C] {A B G : C}

/-- Product of the identity disks in all degrees. -/
def disks (A : C) : Ch C :=
  CochainComplex.of (fun _ => A ⊞ A) (fun _ => biprod.snd ≫ biprod.inl) (by simp)

def disksMap (p : A ⟶ B) : disks A ⟶ disks B :=
  CochainComplex.ofHom (fun _ => biprod.map p p) (by simp [disks])

def toDisks (K : Ch C) (u : ∀ n, K.X n ⟶ B) : K ⟶ disks B :=
  CochainComplex.ofHom (fun n => biprod.lift (u n) (K.d n (n+1) ≫ u (n+1))) (by
    intro n
    apply biprod.hom_ext <;> simp [disks])

lemma disks_rlp (p : A ⟶ B) (hp : ∀ f : G ⟶ B, ∃ g, g ≫ p = f) :
    (cells G).rlp (disksMap p) := by
  apply cells_rlp
  · intro n b
    obtain ⟨x,hx⟩ := hp (b ≫ biprod.fst)
    obtain ⟨y,hy⟩ := hp (b ≫ biprod.snd)
    exact ⟨biprod.lift x y, by apply biprod.hom_ext <;> simp [disksMap,hx,hy]⟩
  · intro n a b ha hab
    change G ⟶ A ⊞ A at a
    change G ⟶ B ⊞ B at b
    have h₁ := congrArg (fun f : G ⟶ A ⊞ A => f ≫ biprod.fst) ha
    have h₂ := congrArg (fun f : G ⟶ B ⊞ B => f ≫ biprod.fst) hab
    simp [disks,disksMap] at h₁ h₂
    obtain ⟨x,hx⟩ := hp (b ≫ biprod.fst)
    refine ⟨biprod.lift x (a ≫ biprod.fst),?_,?_⟩
    · apply biprod.hom_ext <;> simp [disks,h₁]
    · apply biprod.hom_ext <;> simp [disksMap,hx,h₂]

variable [IsGrothendieckAbelian.{u} C]

/-- Each resolution term is projective relative to generator-surjections. -/
lemma liftTerm (K : Ch C) (n : ℤ) (p : A ⟶ B) (hp : ∀ f : G ⟶ B, ∃ g, g ≫ p = f)
    (f : ((resolution G).obj K).X n ⟶ B) : ∃ g, g ≫ p = f := by
  let L := (resolution G).obj K
  let u : ∀ j, L.X j ⟶ B := fun j => if h : j = n then eqToHom (by rw [h]) ≫ f else 0
  have := resolution_llp G K _ (disks_rlp p hp)
  let sq : CommSq 0 (0 : 0 ⟶ L) (disksMap p) (toDisks L u) := ⟨by simp⟩
  refine ⟨sq.lift.f n ≫ biprod.fst,?_⟩
  have e := congrArg (fun t : L ⟶ disks B => t.f n ≫ biprod.fst) sq.fac_right
  change (sq.lift.f n ≫ biprod.map p p) ≫ biprod.fst = biprod.lift (u n) _ ≫ biprod.fst at e
  simpa [u] using e
end TermLifting

open PresheafOfModules
set_option backward.defeqAttrib.useBackward true
lemma retractFree (K : Ch X.Modules) (n : ℤ) :
    let A := ((resolution (generator X)).obj K).X n
    ∃ (F : X.Opensᵒᵖ ⥤ Type u) (s : A ⟶ (sheafify X).obj (freeObj F))
      (p : (sheafify X).obj (freeObj F) ⟶ A), s ≫ p = 𝟙 A := by
  let A := ((resolution (generator X)).obj K).X n
  let a := sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.obj)
  let B := (SheafOfModules.forget X.ringCatSheaf ⋙ restrictScalars (𝟙 X.ringCatSheaf.obj)).obj A
  let F := B.presheaf ⋙ forget Ab
  let q : freeObj F ⟶ B := freeObjDesc (𝟙 _)
  have : Epi q := by
    apply epi_of_surjective
    intro V x
    exact ⟨ModuleCat.freeMk x, ModuleCat.freeDesc_apply (M := B.obj V) (𝟙 (F.obj V)) x⟩
  let p := (a.homEquiv _ A).symm q
  have := freeGenerator_projective X
  have hp (f : generator X ⟶ A) : ∃ g, g ≫ p = f := by
    let t := Projective.factorThru ((a.homEquiv (freeGenerator X) A) f) q
    refine ⟨(sheafify X).map t, ?_⟩
    change (sheafify X).map t ≫ (a.homEquiv _ A).symm q = _
    rw [← a.homEquiv_naturality_left_symm, show t ≫ q = _ from Projective.factorThru_comp _ _,
      Equiv.symm_apply_apply]
  obtain ⟨s,hs⟩ := liftTerm K n p hp (𝟙 A)
  exact ⟨F,s,p,hs⟩

open MonoidalCategory
open private tensorSheafifyLeftIso sheafifyUnit from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
local instance : MonoidalCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

lemma freeTensorMono (F : X.Opensᵒᵖ ⥤ Type u) {A B : X.Modules} (f : A ⟶ B) [Mono f] :
    Mono ((tensorLeft ((sheafify X).obj (freeObj F))).map f) := by
  let T : X.PresheafOfModules := freeObj F
  let η := sheafifyUnit T
  have hv : Mono f.val := (SheafOfModules.forget X.ringCatSheaf).map_mono f
  have h : Mono (𝟙 T ⊗ₘ f.val) := by
    rw [id_tensorHom]
    apply mono_of_injective
    intro V
    let R := Γ(X,V.unop)
    let M := (ModuleCat.free R).obj (F.obj V)
    have : Module.Free R M := by
      change Module.Free R (F.obj V →₀ R)
      infer_instance
    exact Module.Flat.lTensor_preserves_injective_linearMap (R := R) (M := M)
      (f.val.app V).hom (injective_of_mono f.val V)
  let e := tensorSheafifyLeftIso T A
  let d := tensorSheafifyLeftIso T B
  have eq : e.hom ≫ (tensorLeft ((sheafify X).obj T)).map f =
      (sheafify X).map (𝟙 T ⊗ₘ f.val) ≫ d.hom := by
    change (sheafify X).map (η ⊗ₘ 𝟙 A.val) ≫ (sheafify X).map (𝟙 _ ⊗ₘ f.val) =
      (sheafify X).map _ ≫ (sheafify X).map (η ⊗ₘ 𝟙 B.val)
    simp only [← Functor.map_comp, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [← mono_comp_iff_of_isIso e.hom, eq]
  have : Mono ((sheafify X).map (𝟙 T ⊗ₘ f.val)) :=
    @Functor.map_mono _ _ _ _ (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj))
      inferInstance _ _ (𝟙 T ⊗ₘ f.val) h
  infer_instance

open SchemeFoundations.LineBundles (tensorMap)
lemma tensorComp {A B C D E F : X.Modules} (a : A ⟶ B) (b : B ⟶ C)
    (d : D ⟶ E) (e : E ⟶ F) :
    tensorMap a d ≫ tensorMap b e = tensorMap (a ≫ b) (d ≫ e) := by
  change (sheafify X).map (a.val ⊗ₘ d.val) ≫ (sheafify X).map (b.val ⊗ₘ e.val) = _
  rw [← Functor.map_comp,tensorHom_comp_tensorHom]
  rfl

lemma termTensorMono (K : Ch X.Modules) (n : ℤ) {A B : X.Modules} (f : A ⟶ B) [Mono f] :
    Mono ((tensorLeft (((resolution (generator X)).obj K).X n)).map f) := by
  let L := ((resolution (generator X)).obj K).X n
  obtain ⟨F,s,p,h⟩ := retractFree K n
  let T := (sheafify X).obj (freeObj F)
  have : Mono (tensorMap (𝟙 T) f) := freeTensorMono F f
  have hs : tensorMap s (𝟙 A) ≫ tensorMap p (𝟙 A) = 𝟙 _ := by
    rw [tensorComp,h,Category.id_comp]
    exact (tensorLeft L).map_id A
  have : Mono (tensorMap s (𝟙 A)) := mono_of_mono_fac hs
  have eq : tensorMap (𝟙 L) f ≫ tensorMap s (𝟙 B) =
      tensorMap s (𝟙 A) ≫ tensorMap (𝟙 T) f := by
    rw [tensorComp,tensorComp,Category.id_comp,Category.comp_id,Category.comp_id,Category.id_comp]
  exact mono_of_mono_fac eq

attribute [local instance] tensorAdditive
lemma termTensorExact (K : Ch X.Modules) (n : ℤ) :
    (tensorLeft (((resolution (generator X)).obj K).X n)).PreservesHomology := by
  let L := ((resolution (generator X)).obj K).X n
  have := (tensorAdj L).isLeftAdjoint
  have := tensorAdditive L
  have : (tensorLeft L).PreservesMonomorphisms := ⟨fun f _ => termTensorMono K n f⟩
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

section Connecting

def tensorChange {A B : X.Modules} (f : A ⟶ B) : tensorLeft A ⟶ tensorLeft B where
  app M := tensorMap f (𝟙 M)
  naturality {M N} g := by
    change tensorMap (𝟙 A) g ≫ tensorMap f (𝟙 N) = tensorMap f (𝟙 M) ≫ tensorMap (𝟙 B) g
    rw [tensorComp,tensorComp,Category.id_comp,Category.comp_id,Category.id_comp,Category.comp_id]

abbrev resK (K : Ch X.Modules) := (resolution (generator X)).obj K

def coefficients (K : Ch X.Modules) : X.Modules ⥤ Ch X.Modules where
  obj A := ((tensorLeft A).mapHomologicalComplex (.up ℤ)).obj (resK K)
  map f := (NatTrans.mapHomologicalComplex (tensorChange f) (.up ℤ)).app (resK K)
  map_id A := by
    ext n : 1
    exact (tensorLeft A).map_id _
  map_comp {A B C} f g := by
    ext n : 1
    let M := (resK K).X n
    change tensorMap (f ≫ g) (𝟙 M) = tensorMap f (𝟙 M) ≫ tensorMap g (𝟙 M)
    rw [tensorComp,Category.id_comp]

instance coefficientsZero (K : Ch X.Modules) : (coefficients K).PreservesZeroMorphisms where
  map_zero A B := by
    ext n : 1
    let M := (resK K).X n
    have := (tensorHomAdj M).isLeftAdjoint
    exact (tensorRight M).map_zero A B

lemma coefficientsExact (K : Ch X.Modules) {S : ShortComplex X.Modules} (h : S.ShortExact) :
    (S.map (coefficients K)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let M := (resK K).X n
  let e : tensorRight M ≅ tensorLeft M :=
    NatIso.ofComponents (fun A => SchemeFoundations.LineBundles.tensorSymmetry A M)
      (fun {_ _} f => tensorSymmetry_natural f (𝟙 M))
  have := (tensorHomAdj M).isLeftAdjoint
  have : (tensorLeft M).PreservesHomology := termTensorExact K n
  have := Functor.preservesFiniteLimits_of_preservesHomology (tensorLeft M)
  have := Functor.preservesFiniteColimits_of_preservesHomology (tensorLeft M)
  exact (ShortComplex.shortExact_iff_of_iso (S.mapNatIso e)).mpr (h.map_of_exact _)

def coefficientChange {K J : Ch X.Modules} (g : K ⟶ J) :
    coefficients K ⟶ coefficients J where
  app A := ((tensorLeft A).mapHomologicalComplex (.up ℤ)).map
    ((resolution (generator X)).map g)
  naturality _ _ f := (NatTrans.mapHomologicalComplex_naturality (tensorChange f) _).symm

def connecting {S : ShortComplex X.Modules} (h : S.ShortExact) :
    resolvedTensor S.X₃ ⟶ resolvedTensor S.X₁ ⋙ shiftFunctor _ (1 : ℤ) where
  app K := triangleOfSESδ (coefficientsExact K h)
  naturality K J g :=
    (triangleOfSESδ_naturality (coefficientsExact K h) (coefficientsExact J h)
      (S.mapNatTrans (coefficientChange g))).symm
end Connecting

section ExtAction
open CategoryTheory.Abelian
local instance sheafExt (Y : Scheme.{u}) : HasExt.{u+1} Y.Modules :=
  hasExt_of_hasDerivedCategory _

abbrev Action (A B : X.Modules) (n : ℕ) :=
  resolvedTensor A ⟶ resolvedTensor B ⋙ shiftFunctor _ (n : ℤ)

def actZero {A B : X.Modules} (f : A ⟶ B) : Action A B 0 :=
  let t : resolvedTensor A ⟶ resolvedTensor B :=
    whiskerLeft (resolution (generator X))
      (whiskerRight (NatTrans.mapHomologicalComplex (tensorChange f) (.up ℤ)) Q)
  t ≫ whiskerLeft (resolvedTensor B) (shiftFunctorZero _ ℤ).inv

def actStep {S : ShortComplex X.Modules} (h : S.ShortExact) {A : X.Modules}
    {n : ℕ} (t : Action A S.X₃ n) : Action A S.X₁ (n+1) :=
  t ≫ whiskerRight (connecting h) (shiftFunctor _ (n : ℤ)) ≫
    whiskerLeft (resolvedTensor S.X₁)
      (shiftFunctorAdd' _ (1 : ℤ) (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega)).inv

/-- Dimension shifting with the same extension for every input complex. -/
inductive Represents {X : Scheme.{u}} (A : X.Modules) :
    ∀ {B : X.Modules} {n : ℕ}, Ext.{u+1} A B n → Action A B n → Prop
  | zero {B : X.Modules} (f : A ⟶ B) : Represents A (Ext.mk₀ f) (actZero f)
  | step {S : ShortComplex X.Modules} (h : S.ShortExact) {n : ℕ}
      {x : Ext.{u+1} A S.X₃ n} {t : Action A S.X₃ n} (hx : Represents A x t) :
      Represents A (x.comp h.extClass rfl) (actStep h t)

theorem represent {A B : X.Modules} {n : ℕ} (x : Ext.{u+1} A B n) :
    ∃ t, Represents A x t := by
  induction n generalizing B with
  | zero =>
    rw [← Ext.mk₀_homEquiv₀_apply x]
    exact ⟨_,.zero _⟩
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι B))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨y,rfl⟩ := Ext.covariant_sequence_exact₁ A hS x (Ext.eq_zero_of_injective _) rfl
    obtain ⟨t,ht⟩ := ih y
    exact ⟨_,.step hS ht⟩
end ExtAction
attribute [local instance] sheafExt

def unitIso (Y : Scheme.{u}) : tensorLeft (unit Y) ≅ 𝟭 Y.Modules :=
  NatIso.ofComponents SchemeFoundations.LineBundles.tensorUnitLeft (by
    intro A B f
    let L := sheafify Y
    let b := sheafificationAdjunction.{u} (𝟙 Y.ringCatSheaf.obj)
    change L.map (𝟙 (𝟙_ Y.PresheafOfModules) ⊗ₘ f.val) ≫
        (L.map (λ_ B.val).hom ≫ b.counit.app B) =
      (L.map (λ_ A.val).hom ≫ b.counit.app A) ≫ f
    rw [← Category.assoc, ← L.map_comp, id_tensorHom, leftUnitor_naturality,
      L.map_comp, Category.assoc, Category.assoc]
    exact congrArg (fun t => L.map (λ_ A.val).hom ≫ t) (b.counit.naturality f))

def resolvedUnit (Y : Scheme.{u}) : resolvedTensor (unit Y) ≅ Q := by
  let e := NatIso.mapHomologicalComplex (unitIso Y) (.up ℤ) ≪≫
    mapHomologicalComplexIdIso Y.Modules (.up ℤ)
  let t : resolution (generator Y) ⋙ Q ⟶ Q := whiskerRight (augmentation _) Q
  have ht (K : Ch Y.Modules) : IsIso (t.app K) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (augmentation_quasiIso (generator_separates Y) K)
  have : IsIso t := NatIso.isIso_of_isIso_app t
  exact isoWhiskerLeft (resolution (generator Y)) (isoWhiskerRight e Q) ≪≫ asIso t

open CategoryTheory.Abelian
variable (c : ℕ) (d : (pushforward i).mapDerivedCategory ⊣ R)
  (top : R.obj ((singleFunctor X.Modules 0).obj (unit X)) ≅
    ((singleFunctor Z.Modules 0).obj D)⟦-(c : ℤ)⟧)

def traceClass : Ext.{u+1} ((pushforward i).obj D) (unit X) c :=
  let F := (pushforward i).mapDerivedCategory
  let B := (singleFunctor X.Modules 0).obj ((pushforward i).obj D)
  let e := ((pushforward i).mapDerivedCategorySingleFunctor 0).symm.app D
  let t : B⟦-(c : ℤ)⟧ ⟶ (singleFunctor X.Modules 0).obj (unit X) :=
    (e.hom⟦-(c : ℤ)⟧') ≫ (F.commShiftIso (-(c : ℤ))).inv.app _ ≫
      (d.homEquiv _ _).symm top.inv
  Ext.homEquiv.symm ((shiftFunctorCompIsoId _ (-(c : ℤ)) (c : ℤ)
    (neg_add_cancel _)).inv.app B ≫ t⟦(c : ℤ)⟧')

abbrev twist (P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules) :=
  P ⋙ (tensorLeft D).mapDerivedCategory ⋙ shiftFunctor _ (-(c : ℤ))

def makeTrace (t : Action ((pushforward i).obj D) (unit X) c) :
    Q ⋙ twist D c P ⋙ (pushforward i).mapDerivedCategory ⟶ Q :=
  (derivedProjection i D a (-(c : ℤ))).hom ≫
    whiskerRight t (shiftFunctor _ (-(c : ℤ))) ≫
    whiskerLeft (resolvedTensor (unit X))
      (shiftFunctorCompIsoId _ (c : ℤ) (-(c : ℤ)) (add_neg_cancel _)).hom ≫
    (resolvedUnit X).hom

/-- The trace is built from a single Yoneda extension representing the
adjunction counit, simultaneously for all input complexes. -/
def trace :
    Q ⋙ twist D c P ⋙ (pushforward i).mapDerivedCategory ⟶ Q :=
  makeTrace i D a c (represent (traceClass i D c d top)).choose

def evaluation : Q ⋙ twist D c P ⟶ Q ⋙ R where
  app K := (d.homEquiv _ _) ((trace i D a c d top).app K)
  naturality _K _J g := d.homEquiv_naturality_left_square
    ((twist D c P).map (Q.map g)) _ _ (Q.map g) ((trace i D a c d top).naturality g)

/-- The comparison is global even before checking invertibility on charts. -/
def globalEvaluation : twist D c P ⟶ R :=
  (Localization.whiskeringLeftFunctor' Q (HomologicalComplex.quasiIso X.Modules (.up ℤ))
    (DerivedCategory Z.Modules)).preimage (evaluation i D a c d top)

lemma globalEvaluation_app (K : Ch X.Modules) :
    (globalEvaluation i D a c d top).app (Q.obj K) =
      (d.homEquiv _ _) ((trace i D a c d top).app K) := by
  let L := Localization.whiskeringLeftFunctor' Q
    (HomologicalComplex.quasiIso X.Modules (.up ℤ)) (DerivedCategory Z.Modules)
  exact congrArg (fun t => NatTrans.app t K) (L.map_preimage (evaluation i D a c d top))

theorem comparisonOfComponents
    (h : ∀ K, IsIso ((evaluation i D a c d top).app K)) :
    Nonempty (twist D c P ≅ R) := by
  have : IsIso (evaluation i D a c d top) := NatIso.isIso_of_isIso_app _
  exact ⟨(Localization.whiskeringLeftFunctor' Q
    (HomologicalComplex.quasiIso X.Modules (.up ℤ)) (DerivedCategory Z.Modules)).preimageIso
      (asIso (evaluation i D a c d top))⟩
section Normalize
open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] tensorAdditive sheafExt
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}}

abbrev oneAt (X : Scheme.{u}) (j : ℤ) := (CochainComplex.singleFunctor X.Modules j).obj (unit X)

def rightUnit (X : Scheme.{u}) : tensorRight (unit X) ≅ 𝟭 X.Modules :=
  NatIso.ofComponents (G := tensorLeft (unit X)) (fun A => SchemeFoundations.LineBundles.tensorSymmetry A (unit X))
    (fun {_ _} f => tensorSymmetry_natural f (𝟙 _)) ≪≫ unitIso X

def normalize (j : ℤ) (A : X.Modules) :
    (coefficients (oneAt X j)).obj A ⟶ (CochainComplex.singleFunctor X.Modules j).obj A :=
  ((tensorLeft A).mapHomologicalComplex (.up ℤ)).map ((augmentation (generator X)).app _) ≫
    (singleMapHomologicalComplex (tensorLeft A) (.up ℤ) j).hom.app (unit X) ≫
    (CochainComplex.singleFunctor X.Modules j).map ((rightUnit X).hom.app A)

def normalization (X : Scheme.{u}) (j : ℤ) :
    coefficients (oneAt X j) ⟶ CochainComplex.singleFunctor X.Modules j where
  app := normalize j
  naturality {A B} f := by
    let T := NatTrans.mapHomologicalComplex (tensorChange f) (.up ℤ)
    let p := (augmentation (generator X)).app (oneAt X j)
    change T.app (resK _) ≫ _ = _
    unfold normalize
    rw [← Category.assoc, ← T.naturality p, Category.assoc, Category.assoc]
    congr 1
    apply HomologicalComplex.hom_ext
    intro n
    by_cases h : n = j
    · subst n
      simp only [comp_f, singleMapHomologicalComplex_hom_app_self,
        CochainComplex.singleFunctor, single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
      erw [← (tensorChange f).naturality_assoc (singleObjXSelf (.up ℤ) j (unit X)).hom,
        (rightUnit X).hom.naturality_assoc f]
      rfl
    · exact (isZero_single_obj_X (.up ℤ) j B n h).eq_of_tgt _ _

lemma normalizeδ (j : ℤ) {S : ShortComplex X.Modules} (h : S.ShortExact) :
    (connecting h).app (oneAt X j) ≫ (Q.map (normalize j S.X₁))⟦(1 : ℤ)⟧' =
      Q.map (normalize j S.X₃) ≫ triangleOfSESδ
        (h.map_of_exact (HomologicalComplex.single _ (.up ℤ) j)) :=
  triangleOfSESδ_naturality (coefficientsExact _ h) (h.map_of_exact _)
    (S.mapNatTrans (normalization X j))

end Normalize
end GeoVolumeTwo.RegularEvaluation
end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry
open SchemeFoundations.LineBundleSpecs
open Scheme.Modules
open GeoVolumeTwo.ClosedCoinduction
open Specs.SchemeFoundations.LocallyFreeDualTensorHom (tensorLeft)
noncomputable section
namespace GeoVolumeTwo.RegularEvaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard tensorAdditive sheafExt
open DerivedCategory GeoVolumeTwo.ClosedDerivedPullback CategoryTheory.Functor
open HomologicalComplex CategoryTheory.Abelian
set_option backward.defeqAttrib.useBackward true
open CategoryTheory.Pretriangulated
section
variable {C : Type (u+1)} [Category.{u} C] [Abelian C] [HasDerivedCategory.{u+1} C]
def moveSingle (C : Type (u+1)) [Category.{u} C] [Abelian C] [HasDerivedCategory.{u+1} C]
    (j : ℤ) : singleFunctor C j ≅ singleFunctor C 0 ⋙ shiftFunctor _ (-j) :=
  ((singleFunctors C).shiftIso (-j) j 0 (neg_add_cancel j)).symm

def signedSwap (j : ℤ) :
    shiftFunctor (DerivedCategory C) (-j) ⋙ shiftFunctor _ (1:ℤ) ≅
      shiftFunctor _ (1:ℤ) ⋙ shiftFunctor _ (-j) where
  hom := (-j).negOnePow • (shiftFunctorComm _ 1 (-j)).inv
  inv := (-j).negOnePow • (shiftFunctorComm _ 1 (-j)).hom
  hom_inv_id := by ext; simp [Linear.units_smul_comp,Linear.comp_units_smul,smul_smul]
  inv_hom_id := by ext; simp [Linear.units_smul_comp,Linear.comp_units_smul,smul_smul]

lemma cancelSingle {A B D : C} (j : ℤ) (p : A ⟶ B) [Epi p]
    {f g : (singleFunctor C j).obj B ⟶ (singleFunctor C j).obj D}
    (h : (singleFunctor C j).map p ≫ f = (singleFunctor C j).map p ≫ g) : f = g := by
  let F := singleFunctor C j
  rw [← F.map_preimage f, ← F.map_preimage g] at h ⊢
  rw [← F.map_comp, ← F.map_comp] at h
  exact congrArg F.map ((cancel_epi p).mp (F.map_injective h))

lemma boundary (j : ℤ) {S : ShortComplex C} (h : S.ShortExact) :
    triangleOfSESδ (h.map_of_exact (HomologicalComplex.single _ (.up ℤ) j)) ≫
      ((moveSingle C j).hom.app S.X₁)⟦(1:ℤ)⟧' ≫ (signedSwap j).hom.app _ =
    (moveSingle C j).hom.app S.X₃ ≫ h.singleδ⟦-j⟧' := by
  let e := (moveSingle C j).hom
  let s := (-j).negOnePow
  let T := triangleOfSES (h.map_of_exact (HomologicalComplex.single _ (.up ℤ) 0))
  have hT := Triangle.shift_distinguished T (triangleOfSES_distinguished _) (-j)
  obtain ⟨f,hf,hg⟩ := complete_distinguished_triangle_morphism _ _
    (triangleOfSES_distinguished (h.map_of_exact (HomologicalComplex.single _ (.up ℤ) j)))
    hT (e.app S.X₁) (s • e.app S.X₂) (by
      change (singleFunctor C j).map S.f ≫ (s • e.app S.X₂) =
        e.app S.X₁ ≫ (s • ((singleFunctor C 0).map S.f)⟦-j⟧')
      rw [Linear.comp_units_smul,Linear.comp_units_smul,e.naturality]
      rfl)
  have eq : f = e.app S.X₃ := by
    have := h.epi_g
    apply (cancel_mono ((moveSingle C j).inv.app S.X₃)).mp
    apply cancelSingle j S.g
    rw [← Category.assoc, ← Category.assoc]
    change (singleFunctor C j).map S.g ≫ f =
      (s • e.app S.X₂) ≫ (s • ((singleFunctor C 0).map S.g)⟦-j⟧') at hf
    rw [hf,Linear.units_smul_comp,Linear.comp_units_smul,smul_smul,Int.units_mul_self,
      one_smul,e.naturality]
    rfl
  rw [eq] at hg
  change _ ≫ _ = e.app S.X₃ ≫ (s • (h.singleδ⟦-j⟧') ≫ (shiftFunctorComm _ 1 (-j)).hom.app _) at hg
  erw [← Category.assoc,hg]
  simp [signedSwap,s,e,Linear.units_smul_comp,Linear.comp_units_smul,smul_smul]
end

section
variable {C : Type*} [Category* C] [HasShift C ℤ] (G : C ⥤ C)
abbrev Swap (n : ℤ) := G ⋙ shiftFunctor C n ≅ shiftFunctor C n ⋙ G

def swapComp {n m l : ℤ} (p : Swap G n) (q : Swap G m) (h : m+n=l) : Swap G l :=
  let k := shiftFunctorAdd' C m n l h
  isoWhiskerLeft G k ≪≫ isoWhiskerRight q (shiftFunctor _ n) ≪≫
    isoWhiskerLeft (shiftFunctor _ m) p ≪≫ isoWhiskerRight k.symm G

variable {G} {A B D A' B' D' : C} {n m l : ℤ}
lemma compSquare (a : A ⟶ G.obj A') (b : B ⟶ G.obj B') (d : D ⟶ G.obj D')
    (p : Swap G n) (q : Swap G m)
    (f : ShiftedHom A B n) (g : ShiftedHom B D m)
    (f' : ShiftedHom A' B' n) (g' : ShiftedHom B' D' m)
    (hf : f ≫ b⟦n⟧' ≫ p.hom.app B' = a ≫ G.map f')
    (hg : g ≫ d⟦m⟧' ≫ q.hom.app D' = b ≫ G.map g') (h : m+n=l) :
    f.comp g h ≫ d⟦l⟧' ≫ (swapComp G p q h).hom.app D' = a ≫ G.map (f'.comp g' h) := by
  let k := shiftFunctorAdd' C m n l h
  simp only [ShiftedHom.comp,swapComp,Iso.trans_hom,NatTrans.comp_app,
    isoWhiskerRight_hom,isoWhiskerLeft_hom,whiskerLeft_app,whiskerRight_app,
    Iso.symm_hom,Category.assoc,Functor.map_comp]
  rw [← k.inv.naturality_assoc d, Iso.inv_hom_id_app_assoc, Functor.comp_map,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc g,hg,
    Functor.map_comp,Category.assoc]
  erw [p.hom.naturality_assoc g', ← Category.assoc _ (p.hom.app B'),
    ← Category.assoc f, hf]
  simp
end

variable {X : Scheme.{u}}
def norm (j : ℤ) (A : X.Modules) :=
  Q.map (normalize j A) ≫ (moveSingle X.Modules j).hom.app A

lemma normStep (j : ℤ) {S : ShortComplex X.Modules} (h : S.ShortExact) :
    (connecting h).app (oneAt X j) ≫ (norm j S.X₁)⟦(1:ℤ)⟧' ≫ (signedSwap j).hom.app _ =
      norm j S.X₃ ≫ h.singleδ⟦-j⟧' := by
  unfold norm
  rw [Functor.map_comp,Category.assoc,← Category.assoc,normalizeδ,Category.assoc,
    boundary,Category.assoc]

def swapZero {C : Type*} [Category* C] [HasShift C ℤ] (G : C ⥤ C) : Swap G 0 :=
  isoWhiskerLeft G (shiftFunctorZero _ ℤ) ≪≫ isoWhiskerRight (shiftFunctorZero _ ℤ).symm G

lemma normalizeAction (j : ℤ) {A B : X.Modules} {n : ℕ} {x : Ext.{u+1} A B n} {t : Action A B n}
    (h : Represents A x t) :
    ∃ p : Swap (shiftFunctor (DerivedCategory X.Modules) (-j)) (n:ℤ),
      t.app (oneAt X j) ≫ (norm j B)⟦(n:ℤ)⟧' ≫ p.hom.app _ =
        norm j A ≫ x.hom⟦-j⟧' := by
  induction h with
  | @zero B f =>
    refine ⟨swapZero _,?_⟩
    have e := congrArg Q.map ((normalization X j).naturality f)
    simp only [Functor.map_comp] at e
    rw [Ext.mk₀_hom]
    simp only [actZero, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
      ShiftedHom.mk₀, shiftFunctorZero', eqToIso_refl, Iso.refl_inv,
      Iso.trans_inv, NatTrans.id_app, swapZero, Iso.trans_hom,
      isoWhiskerLeft_hom,isoWhiskerRight_hom,Iso.symm_hom,Functor.map_comp,Category.assoc]
    erw [← (shiftFunctorZero _ ℤ).inv.naturality_assoc (norm j B),
      Iso.inv_hom_id_app_assoc,Functor.id_map]
    have hn : Q.map ((coefficients (oneAt X j)).map f) ≫ norm j B =
        norm j A ≫ ((singleFunctor X.Modules 0).map f)⟦-j⟧' := by
      unfold norm
      rw [← Category.assoc]
      erw [e,Category.assoc]
      exact (congrArg (fun k => Q.map (normalize j A) ≫ k) ((moveSingle X.Modules j).hom.naturality f)).trans (Category.assoc _ _ _).symm
    erw [← Category.assoc,hn,Category.assoc,CategoryTheory.Functor.map_id,Category.comp_id]
  | @step S h n x t hx ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨swapComp _ p (signedSwap j) (by omega),?_⟩
    rw [Ext.comp_hom, h.extClass_hom]
    exact compSquare _ _ _ p (signedSwap j) _ _ _ _ hp (normStep j h) _
section
variable {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
lemma eval_injective (D : Z.Modules) (U : X.Opens) :
    Function.Injective ((eval i ((pushforward i).obj D)).app U) := by
  let M := (pushforward i).obj D
  intro s t e
  change Sec i M (i ⁻¹ᵁ U) at s t
  change val s U le_rfl 1 = val t U le_rfl 1 at e
  apply test_ext (i := i) (N := M) (U := U) le_rfl
  intro T l k a
  apply M.isSheaf.section_ext
  intro x hx
  obtain ⟨V,hV,hxV,j⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨V,j,hxV,?_⟩
  change rest M j _ = rest M j _
  have v : V ≤ U := le_trans (show V ≤ T from j) l
  rw [compat s k (pre i v),compat t k (pre i v)]
  obtain ⟨r,hr⟩ := i.app_surjective V hV (res (pre i j) a)
  have ev := congrArg (rest M v) e
  rw [compat s _ (pre i v),compat t _ (pre i v),map_one] at ev
  have h (w : Sec i M (i ⁻¹ᵁ U)) :
      val w V (pre i v) (res (pre i j) a) = r • val w V (pre i v) 1 := by
    rw [← hr]
    simpa [val] using w.property.2.1 V ⟨pre i v⟩ r 1
  rw [h,h,ev]

lemma pushFully (D : Z.Modules) : IsIso ((adj i).unit.app D) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro W
  obtain ⟨U,_,rfl⟩ := liftOpen i (U := ⊤) (W := W) (by simp)
  let f := (adj i).unit.app D
  let g := eval i ((pushforward i).obj D)
  have e (x : Γ(D,i ⁻¹ᵁ U)) : g.app U (f.app _ x) = x :=
    congrArg (fun k => Scheme.Modules.Hom.app k U x) ((adj i).left_triangle_components D)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨Function.LeftInverse.injective e,fun x => ⟨g.app U x,eval_injective i D U (e _)⟩⟩
end
section
open private moduleStalkAdjunction skyscraperModuleFunctor from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
open PresheafOfModules
lemma unitLift {A B : X.Modules} (p : A ⟶ B) (hp : Function.Surjective (p.app ⊤))
    (f : unit X ⟶ B) : ∃ g, g ≫ p = f := by
  let y := B.unitHomEquiv f
  obtain ⟨x,hx⟩ := hp (y.val (op ⊤))
  let k (V : X.Opensᵒᵖ) : op (⊤ : X.Opens) ⟶ V := (homOfLE le_top).op
  let s := sectionsMk (M := A.val) (fun V => A.val.map (k V) x)
    (fun _ _ g => by rw [← PresheafOfModules.map_comp_apply]; rfl)
  refine ⟨A.unitHomEquiv.symm s,B.unitHomEquiv.injective ?_⟩
  rw [SheafOfModules.unitHomEquiv_comp_apply,Equiv.apply_symm_apply]
  apply sections_ext
  intro V
  change p.val.app V (A.val.map (k V) x) = y.val V
  rw [PresheafOfModules.naturality_apply]
  exact (congrArg (B.val.map (k V)) hx).trans (PresheafOfModules.sections_property y (k V))

lemma unitProjective (x : X) : Projective ((stalk x).obj (unit X)) where
  factors {A B} f p hp := by
    let a := moduleStalkAdjunction x
    obtain ⟨g,hg⟩ := unitLift ((skyscraperModuleFunctor x).map p) (sky_surjective x p ⊤)
      (a.homEquiv _ _ f)
    exact ⟨(a.homEquiv _ _).symm g, (a.homEquiv _ _).injective (by
      rw [a.homEquiv_naturality_right,Equiv.apply_symm_apply]; exact hg)⟩

local instance (x : X) : (stalk x).IsLeftAdjoint := (moduleStalkAdjunction x).isLeftAdjoint
local instance (x : X) : (stalk x).Additive := by
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts (stalk x)
  exact Functor.additive_of_preservesBinaryBiproducts _
local instance (x : X) : (stalk x).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

lemma singleProjective (x : X) (j : ℤ) :
    CochainComplex.IsKProjective ((stalkComplex x).obj (oneAt X j)) := by
  erw [CochainComplex.isKProjective_iff_of_iso
    ((singleMapHomologicalComplex (stalk x) (.up ℤ) j).app (unit X))]
  let A := (stalk x).obj (unit X)
  let K := (CochainComplex.singleFunctor _ j).obj A
  have (n : ℤ) : Projective (K.X n) := by
    by_cases h : n = j
    · subst n
      have : Projective A := unitProjective x
      exact Projective.of_iso (singleObjXSelf (.up ℤ) j A).symm this
    · exact (isZero_single_obj_X _ _ A n h).projective
  exact CochainComplex.isKProjective_of_projective K j

variable {Z : Scheme.{u}} (i : Z ⟶ X)
lemma pullAug (j : ℤ) :
    QuasiIso ((pullComplex i).map ((augmentation (generator X)).app (oneAt X j))) := by
  let f : resK (oneAt X j) ⟶ oneAt X j := (augmentation (generator X)).app (oneAt X j)
  have hf := augmentation_quasiIso (generator_separates X) (oneAt X j)
  apply quasiIso_of_stalk
  intro z
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso (pullStalkIso i z)
    (Arrow.mk f))).mpr
  have := stalk_projective (i z) (oneAt X j)
  have := singleProjective (i z) j
  have h := (CochainComplex.IsKProjective.quasiIso_iff ((stalkComplex (i z)).map f)).mp
    (quasiIso_map_of_preservesHomology f (stalk (i z)))
  let E := ModuleCat.extendScalars.{u,u,u} (i.stalkMap z).hom
  have : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (i.stalkMap z).hom).isLeftAdjoint
  have : E.Additive := by
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
    exact Functor.additive_of_preservesBinaryBiproducts E
  exact homotopyEquivalences_le_quasiIso _ _ _
    (E.homotopyEquivalences_mapHomologicalComplex_map _ h)
end

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F : C ⥤ D} {R : D ⥤ C} (d : F ⊣ R)
  {A B : C} {Y W : D}

lemma liftSource (J : E ⥤ C) [(J ⋙ F).Full] [(J ⋙ F).Faithful]
    {M N : E} (a : A ≅ J.obj M) (b : B ≅ J.obj N) (e : F.obj A ≅ F.obj B) :
    ∃ t : A ≅ B, F.map t.hom = e.hom := by
  let q : (J ⋙ F).obj M ≅ (J ⋙ F).obj N := F.mapIso a.symm ≪≫ e ≪≫ F.mapIso b
  refine ⟨a ≪≫ J.mapIso ((J ⋙ F).preimageIso q) ≪≫ b.symm,?_⟩
  have eq : F.map (J.map (((J ⋙ F).preimageIso q).hom)) = q.hom :=
    (J ⋙ F).map_preimage q.hom
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Functor.map_comp,eq]
  simp [q]

lemma transposeArrow (J : E ⥤ C) [(J ⋙ F).Full] [(J ⋙ F).Faithful]
    {M N : E} (a : A ≅ J.obj M) (b : B ≅ J.obj N)
    (f : F.obj A ⟶ Y) (g : F.obj B ⟶ W)
    (e : Arrow.mk f ≅ Arrow.mk g) (h : IsIso (d.homEquiv _ _ g)) :
    IsIso (d.homEquiv _ _ f) := by
  obtain ⟨t,ht⟩ := liftSource J a b (F := F) (Arrow.leftFunc.mapIso e)
  let r : Y ≅ W := Arrow.rightFunc.mapIso e
  have sq : F.map t.hom ≫ g = f ≫ r.hom := by rw [ht]; exact Arrow.w e.hom
  have eq := d.homEquiv_naturality_left_square t.hom g f r.hom sq
  rw [← isIso_comp_right_iff _ (R.map r.hom), ← eq]
  infer_instance

variable [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ]

lemma transposeShift (g : F.obj B ⟶ W) (m : ℤ) (h : IsIso (d.homEquiv _ _ g)) :
    IsIso (d.homEquiv _ _ ((F.commShiftIso m).hom.app B ≫ g⟦m⟧')) := by
  let := d.rightAdjointCommShift ℤ
  have := d.commShift_of_leftAdjoint ℤ
  have eq : (d.homEquiv _ _ g)⟦m⟧' =
      d.homEquiv _ _ ((F.commShiftIso m).hom.app B ≫ g⟦m⟧') ≫ (R.commShiftIso m).hom.app W := by
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, d.shift_unit_app, Category.assoc,
      Functor.commShiftIso_hom_naturality]
  rw [← isIso_comp_right_iff _ ((R.commShiftIso m).hom.app W), ← eq]
  infer_instance

def preArrow {A B T : D} (p : A ⟶ B) [IsIso p] (f : B ⟶ T) :
    Arrow.mk (p ≫ f) ≅ Arrow.mk f :=
  Arrow.isoMk' _ _ (asIso p) (Iso.refl _) (by simp)

def postArrow {A B T : D} (f : A ⟶ B) (p : B ⟶ T) [IsIso p] :
    Arrow.mk (f ≫ p) ≅ Arrow.mk f :=
  (Arrow.isoMk' f _ (Iso.refl _) (asIso p) (by simp)).symm

def shiftArrow {A B M N : D} {f : A ⟶ B} {g : M ⟶ N}
    (e : Arrow.mk f ≅ Arrow.mk g) (m : ℤ) :
    Arrow.mk (f⟦m⟧') ≅ Arrow.mk (g⟦m⟧') := (shiftFunctor D m).mapArrow.mapIso e

def unshiftArrow {A B : D} (f : A ⟶ B) (m l : ℤ) :
    Arrow.mk (((f⟦m⟧')⟦l⟧')⟦-m⟧') ≅ Arrow.mk (f⟦l⟧') :=
  Arrow.isoOfNatIso
    (isoWhiskerRight (shiftFunctorComm D m l) (shiftFunctor D (-m)) ≪≫
      isoWhiskerLeft (shiftFunctor D l) (shiftFunctorCompIsoId D m (-m) (add_neg_cancel m)))
    (Arrow.mk f)
end
section Final
variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  (D : Z.Modules) [PreservesFiniteColimits (pushforward i)]
  [(tensorLeft D).Additive] [PreservesFiniteLimits (tensorLeft D)]
  [PreservesFiniteColimits (tensorLeft D)]
  {P R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
  (a : P ⊣ (pushforward i).mapDerivedCategory)
  (c : ℕ) (d : (pushforward i).mapDerivedCategory ⊣ R)
  (top : R.obj ((singleFunctor X.Modules 0).obj (unit X)) ≅
    ((singleFunctor Z.Modules 0).obj D)⟦-(c : ℤ)⟧)

lemma normIso (j : ℤ) (A : X.Modules)
    (h : QuasiIso (((tensorLeft A).mapHomologicalComplex (.up ℤ)).map
      ((augmentation (generator X)).app (oneAt X j)))) : IsIso (norm j A) := by
  have := (isIso_Q_map_iff_quasiIso _ _).mpr h
  unfold norm normalize
  rw [Functor.map_comp,Functor.map_comp]
  infer_instance

lemma normUnit (j : ℤ) : IsIso (norm j (unit X)) := by
  apply normIso
  let e := NatIso.mapHomologicalComplex (unitIso X) (.up ℤ) ≪≫
    mapHomologicalComplexIdIso X.Modules (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso e
    (Arrow.mk ((augmentation (generator X)).app (oneAt X j))))).mpr
    (augmentation_quasiIso (generator_separates X) _)

lemma normPush (j : ℤ) : IsIso (norm j ((pushforward i).obj D)) := by
  apply normIso
  let e := mapHomologicalComplexCompIso
      (Iso.refl (tensorLeft D ⋙ pushforward i)) (.up ℤ)
  let b := isoWhiskerLeft (pullComplex i) e ≪≫
      mapHomologicalComplexCompIso (projection i D) (.up ℤ)
  have := pullAug i j
  have := quasiIso_map_of_preservesHomology
    ((pullComplex i).map ((augmentation (generator X)).app (oneAt X j))) (tensorLeft D)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso b
    (Arrow.mk ((augmentation (generator X)).app (oneAt X j))))).mp
    (quasiIso_map_of_preservesHomology (((tensorLeft D).mapHomologicalComplex (.up ℤ)).map
      ((pullComplex i).map ((augmentation (generator X)).app (oneAt X j)))) (pushforward i))

def sourceIso (j : ℤ) :
    (twist D c P).obj (Q.obj (oneAt X j)) ≅
    ((singleFunctor Z.Modules j).obj ((tensorLeft D).obj
      ((Scheme.Modules.pullback i).obj (unit X))))⟦-(c:ℤ)⟧ := by
  let f := (pullComplex i).map ((augmentation (generator X)).app (oneAt X j))
  have : IsIso (Q.map f) := (isIso_Q_map_iff_quasiIso _ _).mpr (pullAug i j)
  let e : P.obj (Q.obj (oneAt X j)) ≅
      (singleFunctor Z.Modules j).obj ((Scheme.Modules.pullback i).obj (unit X)) :=
    (resolutionComparison i a).app _ ≪≫ asIso (Q.map f) ≪≫
      Q.mapIso ((singleMapHomologicalComplex (Scheme.Modules.pullback i) (.up ℤ) j).app (unit X))
  exact (shiftFunctor _ (-(c:ℤ))).mapIso
    ((tensorLeft D).mapDerivedCategory.mapIso e ≪≫
      ((tensorLeft D).mapDerivedCategorySingleFunctor j).app _)

abbrev heart (Z : Scheme.{u}) (j : ℤ) (c : ℕ) :=
  singleFunctor Z.Modules j ⋙ shiftFunctor _ (-(c:ℤ))

def heartCompare (j : ℤ) :
    heart Z j c ⋙ (pushforward i).mapDerivedCategory ≅ pushforward i ⋙ heart X j c :=
  isoWhiskerLeft (singleFunctor Z.Modules j)
    ((pushforward i).mapDerivedCategory.commShiftIso (-(c:ℤ))) ≪≫
    isoWhiskerRight ((pushforward i).mapDerivedCategorySingleFunctor j) (shiftFunctor _ (-(c:ℤ)))

def topMap :
    (pushforward i).mapDerivedCategory.obj (((singleFunctor Z.Modules 0).obj D)⟦-(c:ℤ)⟧) ⟶
      (singleFunctor X.Modules 0).obj (unit X) :=
  (d.homEquiv _ _).symm top.inv

def classArrow :
    Arrow.mk (traceClass i D c d top).hom ≅ Arrow.mk ((topMap i D c d top)⟦(c:ℤ)⟧') := by
  let F := (pushforward i).mapDerivedCategory
  let B := (singleFunctor X.Modules 0).obj ((pushforward i).obj D)
  let e := ((pushforward i).mapDerivedCategorySingleFunctor 0).symm.app D
  let k := e.hom⟦-(c : ℤ)⟧' ≫ (F.commShiftIso (-(c : ℤ))).inv.app _
  let l := (shiftFunctorCompIsoId _ (-(c : ℤ)) (c : ℤ) (neg_add_cancel _)).inv.app B
  have eq : (traceClass i D c d top).hom = l ≫ (k ≫ topMap i D c d top)⟦(c:ℤ)⟧' :=
    by unfold traceClass Ext.hom; dsimp only; rw [Equiv.apply_symm_apply]; unfold k; rw [Category.assoc]; rfl
  rw [eq]
  exact preArrow _ _ ≪≫ shiftArrow (preArrow k _) _

lemma traceArrow (j : ℤ) :
    Nonempty (Arrow.mk ((trace i D a c d top).app (oneAt X j)) ≅
      Arrow.mk (((pushforward i).mapDerivedCategory.commShiftIso (-j)).hom.app _ ≫
        (topMap i D c d top)⟦-j⟧')) := by
  let x := traceClass i D c d top
  let t := (represent x).choose
  let K := oneAt X j
  have hu := normUnit (X := X) j
  have hp := normPush i D j
  obtain ⟨p,hp'⟩ := normalizeAction j (represent x).choose_spec
  let b : Arrow.mk (t.app K) ≅ Arrow.mk (x.hom⟦-j⟧') :=
    Arrow.isoMk' _ _ (asIso (norm j ((pushforward i).obj D)))
      (asIso ((norm j (unit X))⟦(c:ℤ)⟧' ≫ p.hom.app _)) hp'.symm
  let r := (shiftFunctorCompIsoId _ (c : ℤ) (-(c : ℤ)) (add_neg_cancel _)).hom.app
    ((resolvedTensor (unit X)).obj K) ≫ (resolvedUnit X).hom.app K
  let v := (derivedProjection i D a (-(c:ℤ))).hom.app K
  let w := ((pushforward i).mapDerivedCategory.commShiftIso (-j)).hom.app
    (((singleFunctor Z.Modules 0).obj D)⟦-(c:ℤ)⟧)
  exact ⟨preArrow v ((t.app K)⟦-(c:ℤ)⟧' ≫ r) ≪≫ postArrow _ r ≪≫
    shiftArrow (b ≪≫ shiftArrow (classArrow i D c d top) (-j)) (-(c:ℤ)) ≪≫
    unshiftArrow (topMap i D c d top) (c:ℤ) (-j) ≪≫
    (preArrow w ((topMap i D c d top)⟦-j⟧')).symm⟩

lemma evalSingle (j : ℤ) :
    IsIso ((globalEvaluation i D a c d top).app (Q.obj (oneAt X j))) := by
  rw [globalEvaluation_app]
  have : IsIso (adj i).unit := by
    have (M : Z.Modules) := pushFully i M
    exact NatIso.isIso_of_isIso_app _
  have := (adj i).fullyFaithfulLOfIsIsoUnit.full
  have := (adj i).fullyFaithfulLOfIsIsoUnit.faithful
  have := Functor.Full.of_iso (heartCompare i c j).symm
  have := Functor.Faithful.of_iso (heartCompare i c j).symm
  let b : (((singleFunctor Z.Modules 0).obj D)⟦-(c:ℤ)⟧)⟦-j⟧ ≅ (heart Z j c).obj D :=
    (shiftFunctorComm _ (-(c:ℤ)) (-j)).app _ ≪≫
      (shiftFunctor _ (-(c:ℤ))).mapIso ((moveSingle Z.Modules j).symm.app D)
  have h : IsIso (d.homEquiv _ _ (topMap i D c d top)) := by
    unfold topMap
    rw [Equiv.apply_symm_apply]
    infer_instance
  exact transposeArrow d (heart Z j c) (sourceIso i D a c j) b _ _
    (traceArrow i D a c d top j).some (transposeShift d _ (-j) h)
end Final

theorem traceUnit : Specs.GeoVolumeTwo.RegularTraceUnit.comparison.{u} := by
  intro Z X i hi c _ hc P R a d D _ ht hl hr top
  exact ⟨globalEvaluation i D a c d top, evalSingle i D a c d top⟩

end GeoVolumeTwo.RegularEvaluation
end

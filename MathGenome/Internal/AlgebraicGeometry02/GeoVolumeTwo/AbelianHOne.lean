import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.AbelianHOne
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.StructureKunneth
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GroupBoundary
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZFlat
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Dimension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo.StructureKunneth
universe u
noncomputable section
namespace GeoVolumeTwo.AbelianHOne
variable {k : Type u} [Field k] {A : SchemeOverRing k}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Geometry
open TopologicalSpace
variable {X : Scheme.{u}}
def Avoidance (X : Scheme.{u}) : Prop :=
  ∀ S : Set (Set X), S.Finite → (∀ Z ∈ S, IsClosed Z) → (∀ Z ∈ S, IsIrreducible Z) →
    ∃ U : X.Opens, IsAffineOpen U ∧ ∀ Z ∈ S, ∃ x ∈ Z, x ∈ U

/-- After n cuts, every irreducible closed set still missed has coheight at least n. -/
lemma partialCover [NoetherianSpace X] (ha : Avoidance X) (n : ℕ) :
    ∃ U : Fin n → X.Opens, (∀ i, IsAffineOpen (U i)) ∧
      ∀ Z : IrreducibleCloseds X, (Z : Set X) ⊆ (↑(⨆ i, U i) : Set X)ᶜ →
        (n : ℕ∞) ≤ Order.coheight Z := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨U,hu,hc⟩ := ih
    obtain ⟨S,hs,hz,hi,he⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible (⨆ i, U i).isOpen.isClosed_compl
    obtain ⟨V,hv,hmeet⟩ := ha S hs hz hi
    let W : Fin (n+1) → X.Opens := Fin.cons V U
    refine ⟨W,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hv
      | succ i => simpa [W] using hu i
    intro Z hZ
    have sub : (Z : Set X) ⊆ ⋃₀ S := by
      rw [← he]
      intro x hx h
      obtain ⟨i,hi'⟩ := Opens.mem_iSup.mp h
      exact hZ hx (Opens.mem_iSup.mpr ⟨i.succ,by simpa [W] using hi'⟩)
    lift S to Finset (Set X) using hs
    obtain ⟨Y,hy,hZY⟩ := isIrreducible_iff_sUnion_isClosed.mp Z.isIrreducible S hz sub
    let T : IrreducibleCloseds X := ⟨Y,hi Y hy,hz Y hy⟩
    have lt : Z < T := by
      refine lt_of_le_not_ge hZY ?_
      obtain ⟨x,hx,hxV⟩ := hmeet Y hy
      exact fun h => hZ (h hx) (Opens.mem_iSup.mpr ⟨0,hxV⟩)
    rw [Nat.cast_succ]
    exact le_trans (add_le_add_left (hc T (by rw [he]; exact Set.subset_sUnion_of_mem hy)) _)
      (Order.coheight_add_one_le lt)

lemma fullCover [NoetherianSpace X] (ha : Avoidance X) (g : ℕ)
    (hg : schemeDimension X = (g : WithBot ℕ∞)) :
    ∃ U : Fin (g+1) → X.Opens, (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ := by
  obtain ⟨U,hU,h⟩ := partialCover ha (g+1)
  refine ⟨U,hU,top_unique ?_⟩
  intro x _
  by_contra hx
  let Z : IrreducibleCloseds X := ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
  have a := h Z (closure_minimal (Set.singleton_subset_iff.mpr hx)
    (⨆ i, U i).isOpen.isClosed_compl)
  have b : (Order.coheight Z : WithBot ℕ∞) ≤ (g : WithBot ℕ∞) := by
    rw [← hg]
    exact Order.coheight_le_krullDim Z
  have d : (g+1 : ℕ) ≤ g := by exact_mod_cast (a.trans (WithBot.coe_le_coe.mp b))
  omega

open Specs.GeoVolumeTwo.GroupBoundary (Point rightTranslate)
open GroupBoundary (value)
open MonObj GrpObj MonoidalCategory CartesianMonoidalCategory
/-- Choose a closed point on each component and translate a fixed affine open
to contain them all. The good translation parameters form an open containing
the generic point, so we can choose a rational parameter. -/
lemma avoidance [IsAlgClosed k] [GrpObj A] [IsIntegral A.left] [IsProper A.hom] :
    Avoidance A.left := by
  classical
  let : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  obtain ⟨_, ⟨U,hU,rfl⟩, hx, _⟩ := A.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint A.left)) isOpen_univ
  intro S hs hc hi
  let : Finite S := hs
  have ex (Z : S) : ∃ g : Point A, value g ∈ Z.val := by
    obtain ⟨x,hx',hxC⟩ := nonempty_inter_closedPoints (hi _ Z.prop).1
      (hc _ Z.prop).isLocallyClosed
    refine ⟨Over.homMk (pointOfClosedPoint A.hom x hxC) (pointOfClosedPoint_comp _ _ _),?_⟩
    change pointOfClosedPoint A.hom x hxC _ ∈ Z.val
    rwa [pointOfClosedPoint_apply]
  choose g hg using ex
  let l (Z : S) := (toUnit A ≫ g Z) * (𝟙 A)
  have il (Z : S) : IsIso (l Z).left := GroupBoundary.leftIso _
  let V := ⋂ Z : S, (l Z).left ⁻¹' (U : Set A.left)
  have ho : IsOpen V := isOpen_iInter_of_finite fun Z => U.isOpen.preimage (l Z).left.continuous
  have hn : genericPoint A.left ∈ V := by
    apply Set.mem_iInter.mpr
    intro Z
    change (l Z).left (genericPoint A.left) ∈ U
    rw [genericPoint_eq_of_isOpenImmersion (l Z).left]
    exact hx
  obtain ⟨y,hy,hyc⟩ := nonempty_inter_closedPoints ⟨_,hn⟩ ho.isLocallyClosed
  let w : Point A := Over.homMk (pointOfClosedPoint A.hom y hyc) (pointOfClosedPoint_comp _ _ _)
  let := GroupBoundary.rightIso w
  refine ⟨_,hU.preimage_of_isIso (rightTranslate w),?_⟩
  intro Z hZ
  let z : S := ⟨Z,hZ⟩
  refine ⟨_,hg z,?_⟩
  have e : g z ≫ ((𝟙 A) * (toUnit A ≫ w)) = w ≫ l z := by
    simp [l,MonObj.comp_mul,← Category.assoc]
  change value (g z ≫ ((𝟙 A) * (toUnit A ≫ w))) ∈ U
  rw [e]
  change (l z).left (pointOfClosedPoint A.hom y hyc _) ∈ U
  rw [pointOfClosedPoint_apply]
  exact Set.mem_iInter.mp hy z

lemma vanish [IsAlgClosed k] [GrpObj A] [IsIntegral A.left] [IsProper A.hom]
    (g : ℕ) (hg : schemeDimension A.left = (g : WithBot ℕ∞)) (n : ℕ) (hn : g < n) :
    Subsingleton (H A n) := by
  let := LocallyOfFiniteType.isLocallyNoetherian A.hom
  let := QuasiCompact.compactSpace_of_compactSpace A.hom
  let : AlgebraicGeometry.IsNoetherian A.left := { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  obtain ⟨U,hU,ht⟩ := fullCover (avoidance (A := A)) g hg
  let V (i : ULift.{u} (Fin (g+1))) := U i.down
  have hv : (⨆ i, V i) = ⊤ := top_unique (ht.ge.trans
    (iSup_le fun i => le_iSup V (ULift.up i)))
  obtain ⟨e,he,_⟩ := coverWithCup A V hv (fun i => hU i.down)
  let B : Cover A := ⟨_,inferInstance,inferInstance,V,hv,ZCoh.cech.1 A.hom V
    (fun i => hU i.down), e,he⟩
  constructor
  intro a b
  obtain ⟨v,hv'⟩ := rep_exists B a
  obtain ⟨w,hw⟩ := rep_exists B b
  apply rep_unique B hv' hw
  intro t
  have c := Fintype.card_le_of_injective (fun i => (t i).down)
    (ULift.down_injective.comp t.injective)
  simp only [Fintype.card_fin] at c
  omega
lemma descend {K : Type u} [Field K] [Algebra k K] (M : ModuleCat.{u} k)
    (hm : Subsingleton ((ModuleCat.extendScalars (algebraMap k K)).obj M)) :
    Subsingleton M := by
  by_contra! h
  let N := (ModuleCat.restrictScalars (algebraMap k K)).obj (ModuleCat.of K K)
  have : Nontrivial N := inferInstanceAs (Nontrivial K)
  have : Nontrivial (TensorProduct k N M) := by infer_instance
  exact not_nontrivial_iff_subsingleton.mpr (show Subsingleton (TensorProduct k N M) from hm) this

open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange (fibreProjection changeBase)
open SchemeFoundations.LineBundleSpecs (unit)

/-- Descend vanishing from the algebraic closure by flat base change. -/
lemma vanish_field [GrpObj A] (ha : IsAbelianVariety A)
    (g : ℕ) (hg : schemeDimension A.left = (g : WithBot ℕ∞)) (n : ℕ) (hn : g < n) :
    Subsingleton (H A n) := by
  let K := AlgebraicClosure k
  let φ := algebraMap k K
  let b := Spec.map (CommRingCat.ofHom φ)
  let B : SchemeOverRing K := (changeBase φ).obj A
  have : IsProper A.hom := ha.1
  have : GeometricallyIntegral A.hom := ha.2
  let : GrpObj B := changeGroup A b
  have : IsProper B.hom := inferInstanceAs (IsProper (Limits.pullback.snd A.hom b))
  have : GeometricallyIntegral B.hom :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.snd A.hom b))
  have : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  have hd : schemeDimension B.left = (g : WithBot ℕ∞) :=
    (Dimension.dimensionBaseChange k K A.hom).trans hg
  have := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨e,_⟩ := ZFlat.field (R := K) A (unit A.left) (unitQC A.left) n
  let i := SchemeFoundations.LineBundles.pullbackUnitIso (fibreProjection φ A)
  let E := e ≪≫ (baseCohomology B.hom ⊤ n).mapIso i
  have := vanish (A := B) g hd n hn
  apply descend (K := K)
  exact E.toLinearEquiv.injective.subsingleton

end Geometry

section Products
open Grid
lemma bijective : BijectiveExternal (operations k) := by
  intro X Y hx hy
  obtain ⟨I,o,fin,U,V,p⟩ := exists_rectangular hx hy
  obtain ⟨f,hf,he⟩ := comparison U V p hx hy
  exact external_grid hx hy U V (rectangles U V p) (fun _ => inf_le_left)
    (fun _ => inf_le_right) f he hf

open MonObj GrpObj CartesianMonoidalCategory MonoidalCategory
variable (h : Good A)
def addMap (A : SchemeOverRing k) [GrpObj A] : pair A A ⟶ A :=
  left A A * right A A

include h in
lemma primitive [GrpObj A] (a : H A 1) :
    (operations k).pull (addMap A) 1 a = (operations k).pull (left A A) 1 a + (operations k).pull (right A A) 1 a := by
  let e : point k ⟶ A := 1
  have hl : faceL A A e ≫ addMap A = 𝟙 A := by
    have u : faceL A A e ≫ left A A = 𝟙 A := by
      apply Over.OverMorphism.ext
      simp [faceL,left]
    have v : faceL A A e ≫ right A A = terminal A ≫ e := by
      apply Over.OverMorphism.ext
      simp [faceL,right,terminal]
    rw [addMap, MonObj.comp_mul,u,v,show e = 1 from rfl, MonObj.comp_one,_root_.mul_one]
  have hr : faceR A A e ≫ addMap A = 𝟙 A := by
    have u : faceR A A e ≫ right A A = 𝟙 A := by
      apply Over.OverMorphism.ext
      simp [faceR,right]
    have v : faceR A A e ≫ left A A = terminal A ≫ e := by
      apply Over.OverMorphism.ext
      simp [faceR,left,terminal]
    rw [addMap,MonObj.comp_mul,v,u,show e = 1 from rfl,MonObj.comp_one,_root_.one_mul]
  obtain ⟨E,he,hi⟩ := faces (canonical k) (functorial k)
    (fun X Y x y => (bijective X Y x y 1).surjective) A A h h e e
  rw [← hi, LinearEquiv.eq_symm_apply, he,
    pull_section (functorial k) h (.prod h h) _ _ hl,
    pull_section (functorial k) h (.prod h h) _ _ hr]

local notation "cupp" => Operations.cup (operations k)
local notation "Δ" => Operations.pull (operations k)
local notation "χ" => cross (operations k) A A

variable (f : H A 1 →ₗ[k] k)
/-- Sums of cross products whose right degree is at least two, or whose
right degree is one with right factor killed by f. -/
inductive ErrorTerm : ∀ n, H (pair A A) n → Prop
  | zero (n) : ErrorTerm n 0
  | add {n x y} : ErrorTerm n x → ErrorTerm n y → ErrorTerm n (x+y)
  | scale {n x} (r : k) : ErrorTerm n x → ErrorTerm n (r • x)
  | single (i) (a : H A i) (b : H A 1) : f b = 0 → ErrorTerm (i+1) (χ i 1 a b)
  | high (i j) (a : H A i) (b : H A j) : 2 ≤ j → ErrorTerm (i+j) (χ i j a b)

lemma transport {i j} {a : H (pair A A) i} {b : H (pair A A) j}
    (e : i = j) (u : HEq a b) (t : ErrorTerm f j b) : ErrorTerm f i a := by
  subst j
  rwa [eq_of_heq u]

include h in
lemma mulError {n x} (t : ErrorTerm f n x) (v : H A 1) :
    ErrorTerm f (n+1) (cupp (pair A A) n 1 x (Δ (left A A) 1 v + Δ (right A A) 1 v)) := by
  have el : Δ (left A A) 1 v = χ 1 0 v (one h) := by
    unfold cross
    rw [pull_one (.prod h h) h,cup_one (.prod h h)]
  have er : Δ (right A A) 1 v = χ 0 1 (one h) v := by
    unfold cross
    rw [pull_one (.prod h h) h,eq_of_heq (one_cup (.prod h h) (i := 1) _)]
  induction t with
  | zero => rw [map_zero,LinearMap.zero_apply]; exact .zero _
  | add _ _ a b => rw [map_add (cupp (pair A A) _ 1),LinearMap.add_apply]; exact .add a b
  | scale r _ a => rw [map_smul,LinearMap.smul_apply]; exact .scale r a
  | single i a b hb =>
    rw [el,er,map_add]
    refine .add ?_ ?_
    · refine transport f (by omega) (signedProduct k A A h h i 1 1 0 a b v (one h)) ?_
      rw [cup_one h]
      exact .scale _ (.single _ _ _ hb)
    · exact transport f (by omega) (signedProduct k A A h h i 1 0 1 a b (one h) v)
        (.scale _ (.high _ _ _ _ le_rfl))
  | high i j a b hj =>
    rw [el,er,map_add]
    refine .add ?_ ?_
    · exact transport f (by omega) (signedProduct k A A h h i j 1 0 a b v (one h))
        (.scale _ (.high _ _ _ _ hj))
    · exact transport f (by omega) (signedProduct k A A h h i j 0 1 a b (one h) v)
        (.scale _ (.high _ _ _ _ (by omega)))

/-- Extract bidegree (n-1,1) and apply f to the right factor. -/
def contract : ∀ n, H (pair A A) n →ₗ[k] H A (n-1)
  | 0 => 0
  | n+1 =>
    let E := LinearEquiv.ofBijective _ (bijective A A h h (n+1))
    let π := DirectSum.component k (Split (n+1)) (block (H A) (H A)) ⟨(n,1),rfl⟩
    let L : H A n →ₗ[k] H A 1 →ₗ[k] H A n := ((LinearMap.lsmul k (H A n)).comp f).flip
    (TensorProduct.lift L).comp (π.comp E.symm.toLinearMap)

lemma contract_ext (n) (x : StructureKunneth.tensor (H A) (H A) (n+1)) :
    contract h f (n+1) (external (operations k) A A (n+1) x) =
    TensorProduct.lift (M := H A n) (((LinearMap.lsmul k (H A n)).comp f).flip)
      (DirectSum.component k (Split (n+1)) (block (H A) (H A)) ⟨(n,1),rfl⟩ x) := by
  let E := LinearEquiv.ofBijective _ (bijective A A h h (n+1))
  let π := DirectSum.component k (Split (n+1)) (block (H A) (H A)) ⟨(n,1),rfl⟩
  let L := TensorProduct.lift ((LinearMap.lsmul k (H A n)).comp f).flip
  exact congrArg (fun z => L (π z)) (E.symm_apply_apply x)

lemma contract_single (i) (a : H A i) (b : H A 1) :
    contract h f (i+1) (χ i 1 a b) = f b • a := by
  rw [← external_pure,contract_ext,pureTensor,DirectSum.component.lof_self]
  rfl

lemma contract_other (i j) (a : H A i) (b : H A j) (hj : j ≠ 1) :
    contract h f (i+j) (χ i j a b) = 0 := by
  have aux (n : ℕ) (s : Split n) (hs : s.val.2 ≠ 1) (x : block (H A) (H A) s) :
      contract h f n (external (operations k) A A n
        (DirectSum.lof k _ (block (H A) (H A)) s x)) = 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [contract_ext, DirectSum.component.of, dite_eq_right, map_zero]
      exact fun e => hs (congrArg (fun s : Split (n+1) => s.val.2) e)
  rw [← external_pure]
  exact aux _ ⟨(i,j),rfl⟩ hj (TensorProduct.tmul k a b)

lemma kill {n x} (t : ErrorTerm f n x) : contract h f n x = 0 := by
  induction t with
  | zero => exact map_zero _
  | add _ _ a b => rw [map_add,a,b,add_zero]
  | scale _ _ a => rw [map_smul,a,smul_zero]
  | single _ _ _ hb => rw [contract_single,hb,zero_smul]
  | high _ _ _ _ hj => exact contract_other h f _ _ _ _ (by omega)

def wedge : ∀ n, (Fin n → H A 1) → H A n
  | 0, _ => one h
  | n+1, v => cupp A n 1 (wedge n (Fin.init v)) (v (Fin.last n))

variable [GrpObj A]

lemma expand {n} (v : Fin n → H A 1) (w : H A 1)
    (t : ∃ x, ErrorTerm f n x ∧ Δ (addMap A) n (wedge h n v) =
        Δ (left A A) n (wedge h n v) + x) :
    ∃ x, ErrorTerm f (n+1) x ∧
      Δ (addMap A) (n+1) (cupp A n 1 (wedge h n v) w) =
        Δ (left A A) (n+1) (cupp A n 1 (wedge h n v) w) +
        χ n 1 (wedge h n v) w + x := by
  obtain ⟨x,hx,e⟩ := t
  refine ⟨_,mulError h f hx w,?_⟩
  rw [(functorial k).2.2 (.prod h h) h, (functorial k).2.2 (.prod h h) h (left A A),
    e, primitive h, map_add (cupp (pair A A) n 1),LinearMap.add_apply,map_add]
  rfl

lemma expansion {n} (v : Fin n → H A 1) (hv : ∀ i, f (v i) = 0) :
    ∃ x, ErrorTerm f n x ∧ Δ (addMap A) n (wedge h n v) =
        Δ (left A A) n (wedge h n v) + x := by
  induction n with
  | zero =>
    refine ⟨0,.zero _,?_⟩
    rw [wedge,pull_one (.prod h h) h,pull_one (.prod h h) h,add_zero]
  | succ n ih =>
    obtain ⟨x,hx,e⟩ := expand h f (Fin.init v) (v (Fin.last n))
      (ih (Fin.init v) (fun i => hv i.castSucc))
    refine ⟨_,.add (.single n (wedge h n (Fin.init v)) _ (hv (Fin.last n))) hx,?_⟩
    rw [wedge,e,add_assoc]

/-- Separate the last class from the span of its predecessors. Applying the
corresponding contraction to the coproduct leaves only the product of the
predecessors times a nonzero scalar. Iterating detects one permutation
without requiring that the factorial be invertible. -/
lemma wedge_ne {n} (v : Fin n → H A 1) (hv : LinearIndependent k v) :
    wedge h n v ≠ 0 := by
  induction n with
  | zero => exact one_ne h
  | succ n ih =>
    have hi : LinearIndependent k (Fin.init v : Fin n → H A 1) ∧
        v (Fin.last n) ∉ Submodule.span k (Set.range (Fin.init v)) := by
      rw [← linearIndependent_finSnoc,Fin.snoc_init_self]
      exact hv
    obtain ⟨l,hl,hk⟩ := Submodule.exists_le_ker_of_notMem hi.2
    obtain ⟨x,hx,e⟩ := expand h l (Fin.init v) (v (Fin.last n))
      (expansion h l (Fin.init v) (fun i => hk (Submodule.subset_span ⟨i,rfl⟩)))
    intro hz
    rw [wedge] at hz
    rw [hz,map_zero,map_zero,zero_add] at e
    have eq := congrArg (contract h l (n+1)) e
    rw [map_zero,map_add,kill h l hx,add_zero,contract_single] at eq
    exact smul_ne_zero hl (ih _ hi.1) eq.symm

include h in
lemma rank_of_vanish (g : ℕ) (hg : Subsingleton (H A (g+1))) :
    Module.rank k (H A 1) ≤ (g : Cardinal) := by
  by_contra! e
  have hu : ((g+1 : ℕ) : Cardinal) ≤ Module.rank k (H A 1) := by
    rw [Nat.cast_add,Nat.cast_one,Cardinal.natCast_add_one_le_iff]
    exact e
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_rank hu
  exact wedge_ne h v hv (Subsingleton.elim _ _)

end Products

theorem dimensionBound : Specs.GeoVolumeTwo.AbelianHOne.dimensionBound.{u} := by
  intro k _ A _ ha g hg
  have : IsProper A.hom := ha.1
  have : GeometricallyIntegral A.hom := ha.2
  exact rank_of_vanish (.factor A) g (vanish_field ha g hg (g+1) (Nat.lt_succ_self g))

end GeoVolumeTwo.AbelianHOne

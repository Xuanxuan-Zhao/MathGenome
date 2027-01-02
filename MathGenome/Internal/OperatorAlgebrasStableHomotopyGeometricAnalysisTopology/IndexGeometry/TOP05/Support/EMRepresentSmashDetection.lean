import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresentSmashDetection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentLetters
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsSmashComparison
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeEZ

/-!
Pull the smash class back to the relative tensor complex using integral
Eilenberg–Zilber. The open pairs obtained by attaching intervals show
that this pullback is injective. The realization maps from raw simplicial
chains are homotopy equivalences before projecting off the basepoint,
and that projection splits. This allows arbitrary coefficient groups.

In degree p + q the projected comparison only sees bidegree (p,q).
Each pair of generating simplices comes from two letters. A coboundary
on the sphere tensor vanishes on their images because the preceding
degree of the projected sphere comparison is zero.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open JointGeometry.Spectra.Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open Top03.Products.Expected
namespace IndexGeometry.TOP05.EMSmashDetection
open EMRepresentSpec SmashSpec OrdinarySpec SmashComparison EMLetters
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem comparison : EMSmashDetectionSpec.comparison.{u,v} := by
  intro X Y cx cy
  obtain ⟨r,hr⟩ := retract X cx
  obtain ⟨s,hs⟩ := retract Y cy
  let R : Ret X := ⟨r,hr⟩
  let S : Ret Y := ⟨s,hs⟩
  refine ⟨thick_open X,thick_open Y,?_⟩
  intro k _
  have := forgetIso X Y
  exact ⟨isoPair _ _ R.big R.small k,isoPair _ _ S.big S.small k,
    isoPair (downProd X Y) (pm R.lift S.lift) (ph R.big S.big) (ph R.small S.small) k,
    ofIso (forgetK X Y) k,smashIso R S k⟩

open P202.ThomClass
open scoped TensorProduct Simplicial
open private totalTensorMap_comp from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.TensorQuotient

abbrev N := ChainComplex (ModuleCat.{u} ℤ) ℕ
abbrev tot (D E : N.{u}) := totalTensorComplex ℤ D E
abbrev tm {D E D' E' : N.{u}} (f : D ⟶ D') (g : E ⟶ E') := totalTensorMap ℤ f g

section
variable {R : Type v} [CommRing R] {D E : Chain.{v,u} R} (L : Chain.{v,u} R) {f g : D ⟶ E} (h : Homotopy f g)
/-- The homotopy on the left tensor factor has no extra sign. -/
def firstH (n : ℕ) : TensorTotal R D L n →ₗ[R] TensorTotal R E L (n+1) where
  toFun z i := match i with
    | ⟨(0,_),_⟩ => 0
    | ⟨(p+1,q),hi⟩ => TensorProduct.map (h.hom p (p+1)).hom LinearMap.id
        (z ⟨(p,q),by omega⟩)
  map_add' x y := by ext ⟨⟨p,q⟩,hi⟩; cases p <;> simp
  map_smul' a x := by ext ⟨⟨p,q⟩,hi⟩; cases p <;> simp [map_smul]

include h in
lemma firstZero (q : ℕ) (z : D.X 0 ⊗[R] L.X q) :
    TensorProduct.map (f.f 0).hom LinearMap.id z =
      tensorLeftBoundary R E L 0 q (TensorProduct.map (h.hom 0 1).hom LinearMap.id z) +
      TensorProduct.map (g.f 0).hom LinearMap.id z := by
  have he : f.f 0 = h.hom 0 1 ≫ E.d 1 0 + g.f 0 := by
    simpa only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add]
      using h.comm 0
  rw [he]
  induction z using TensorProduct.inductionOn with
  | add z w a b => simp only [map_add,a,b]; abel
  | tmul a b => simp [TensorProduct.add_tmul,tensorLeftBoundary]

lemma firstSucc (p q : ℕ) (z : D.X (p+1) ⊗[R] L.X q) :
    TensorProduct.map (f.f (p+1)).hom LinearMap.id z =
      TensorProduct.map (h.hom p (p+1)).hom LinearMap.id (tensorLeftBoundary R D L p q z) +
      tensorLeftBoundary R E L (p+1) q (TensorProduct.map (h.hom (p+1) (p+2)).hom LinearMap.id z) +
      TensorProduct.map (g.f (p+1)).hom LinearMap.id z := by
  have he : f.f (p+1) = D.d (p+1) p ≫ h.hom p (p+1) +
      h.hom (p+1) (p+2) ≫ E.d (p+2) (p+1) + g.f (p+1) := by
    simpa only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] using h.comm (p+1)
  rw [he]
  induction z using TensorProduct.inductionOn with
  | add z w a b => simp only [map_add,a,b]; abel
  | tmul a b => simp [TensorProduct.add_tmul,tensorLeftBoundary]

include h in
def firstHomotopy : Homotopy (totalTensorMap R f (𝟙 L)) (totalTensorMap R g (𝟙 L)) := by
  refine P202.EilenbergZilber.homotopyOfComponents R _ _
    (fun n => ModuleCat.ofHom (firstH L h n)) ?_ ?_
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext i
    rcases i with ⟨⟨p,q⟩,hi⟩
    obtain ⟨rfl,rfl⟩ : p = 0 ∧ q = 0 := by omega
    change tensorTotalMap R f (𝟙 L) 0 z ⟨(0,0),hi⟩ = tensorTotalBoundary R E L 0 (firstH L h 0 z) ⟨(0,0),hi⟩ + tensorTotalMap R g (𝟙 L) 0 z ⟨(0,0),hi⟩
    simpa [totalTensorMap,tensorTotalMap,tensorTotalBoundary,firstH] using
      firstZero L h 0 (z ⟨(0,0),rfl⟩)
  · intro n
    simp only [totalTensorComplex, ChainComplex.of.d, dite_true, eqToHom_refl,
      Category.id_comp]
    rw [dite_eq_left (show n+2 = n+1+1 from rfl)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext i
    rcases i with ⟨⟨p,q⟩,hi⟩
    cases p with
    | zero =>
      simpa [totalTensorMap,tensorTotalMap,tensorTotalBoundary,firstH] using
        firstZero L h q (z ⟨(0,q),hi⟩)
    | succ p =>
      have aux (x : D.X p ⊗[R] L.X (q+1)) :
          tensorRightBoundary R E L (p+1) q
            (TensorProduct.map (h.hom p (p+1)).hom LinearMap.id x) =
          TensorProduct.map (h.hom p (p+1)).hom LinearMap.id
            (tensorRightBoundary R D L p q x) := by
        induction x using TensorProduct.inductionOn with
        | add x y a b => simp [a,b]
        | tmul a b => rfl
      change tensorTotalMap R f (𝟙 L) _ z ⟨(p+1,q),hi⟩ =
        firstH L h n (tensorTotalBoundary R D L n z) ⟨(p+1,q),hi⟩ +
        tensorTotalBoundary R E L (n+1) (firstH L h (n+1) z) ⟨(p+1,q),hi⟩ +
        tensorTotalMap R g (𝟙 L) _ z ⟨(p+1,q),hi⟩
      simp only [tensorTotalMap,tensorTotalBoundary,firstH,LinearMap.coe_mk,AddHom.coe_mk,
        id_f,ModuleCat.hom_id,map_add,map_zsmul,aux,pow_succ,mul_smul,neg_one_zsmul,smul_neg]
      rw [firstSucc L h p q (z ⟨(p+1,q),hi⟩)]
      abel
end

lemma tensorEquiv {D E D' E' : N.{u}} (a : HomotopyEquiv D D') (b : HomotopyEquiv E E') :
    ∃ e : HomotopyEquiv (tot D E) (tot D' E'), e.hom = tm a.hom b.hom := by
  let i : HomotopyEquiv (tot D E) (tot D' E) :=
    { hom := tm a.hom (𝟙 E)
      inv := tm a.inv (𝟙 E)
      homotopyHomInvId := by
        unfold tm
        rw [totalTensorMap_comp,Category.id_comp,← totalTensorMap_id ℤ D E]
        exact firstHomotopy E a.homotopyHomInvId
      homotopyInvHomId := by
        unfold tm
        rw [totalTensorMap_comp,Category.id_comp,← totalTensorMap_id ℤ D' E]
        exact firstHomotopy E a.homotopyInvHomId }
  refine ⟨i.trans (totalTensorHomotopyEquiv ℤ D' b),?_⟩
  change totalTensorMap ℤ a.hom (𝟙 E) ≫ totalTensorMap ℤ (𝟙 D') b.hom = _
  rw [totalTensorMap_comp,Category.comp_id,Category.id_comp]


open P202Specs.RelativeCupProduct (sumToUnion)
open P202.RelativeCupProduct (sumChainMap sumChainMap_union)
open Top03Specs.QuotientEZ (Comparison)
attribute [local instance] forgetIso
abbrev axis (X Y : BasedSpace.{u}) := productSubspaces (pt X) (pt Y)
abbrev rc (X : BasedSpace.{u}) := nonnegative ℤ ℤ (pt X)
abbrev rp {X Y : BasedSpace.{u}} (f : BasedMap X Y) :=
  relativeMap (chainFunctor ℤ ℤ) (pointed f)
abbrev extN := (degreeEmbedding 0).extendFunctor (ModuleCat.{u} ℤ)
abbrev crossMap (e : Comparison.{0,u} ℤ) (X Y : BasedSpace.{u}) :
    extN.obj (tot (rc X) (rc Y)) ⟶ red (Spaces.smashProduct X Y) :=
  e.shuffle (pt X) (pt Y) ≫ sumToUnion ℤ (axis X Y) ≫
    inv (F.map (forgetK X Y)) ≫ F.map (collapse X Y)

lemma crossNat (e : Comparison.{0,u} ℤ) {X Y X' Y' : BasedSpace.{u}}
    (f : BasedMap X X') (g : BasedMap Y Y') :
    extN.map (tm (rp f) (rp g)) ≫ crossMap e X' Y' =
      crossMap e X Y ≫ OrdinarySpec.push (sm f g) := by
  have h : inv (F.map (forgetK X Y)) ≫ F.map (km f g) =
      F.map (fatMap f g) ≫ inv (F.map (forgetK X' Y')) := by
    apply (cancel_epi (F.map (forgetK X Y))).mp
    apply (cancel_mono (F.map (forgetK X' Y'))).mp
    rw [IsIso.hom_inv_id_assoc,Category.assoc,Category.assoc,IsIso.inv_hom_id,
      Category.comp_id,← F.map_comp,← F.map_comp]
    exact F.congr_map (PairMap.ext _ _ rfl)
  have k : F.map (collapse X Y) ≫ OrdinarySpec.push (sm f g) =
      F.map (km f g) ≫ F.map (collapse X' Y') := by
    change F.map _ ≫ F.map (pointed (sm f g)) = _
    rw [← F.map_comp,← F.map_comp]
    exact F.congr_map (PairMap.ext _ _ rfl)
  have s : extN.map (tm (rp f) (rp g)) ≫ e.shuffle (pt X') (pt Y') =
      e.shuffle (pt X) (pt Y) ≫ sumChainMap ℤ (productPairMap (pointed f) (pointed g)) :=
    e.shuffle_natural (pointed f) (pointed g)
  have t : sumChainMap ℤ (productPairMap (pointed f) (pointed g)) ≫
      sumToUnion ℤ (axis X' Y') = sumToUnion ℤ (axis X Y) ≫ F.map (fatMap f g) :=
    sumChainMap_union ℤ _
  unfold crossMap
  rw [← Category.assoc,s,Category.assoc,← Category.assoc (sumChainMap _ _),t]
  simp only [Category.assoc,k]
  rw [← Category.assoc (inv (F.map (forgetK X Y))) (F.map (km f g)),h,Category.assoc]

variable {C : Type u} [AddCommGroup C]
abbrev co (C : Type u) [AddCommGroup C] (i : ℤ) :=
  contra.{u,u} C ⋙ homologyFunctor _ _ i

lemma coIso {D E : Ch.{u}} (f : D ⟶ E) (i : ℤ) (h : isoOnGroups f C) :
    IsIso ((co C i).map f.op) := by
  have := h.2
  change IsIso (homologyMap ((contra C).map f.op) i)
  infer_instance

/-- The sum-to-union map becomes injective on cohomology by pulling back
to the open pairs. Only this direction is needed. -/
lemma crossMono (e : Comparison.{0,u} ℤ) (X Y : BasedSpace.{u})
    (a : Nonempty (Spaces.basedCells X)) (b : Nonempty (Spaces.basedCells Y))
    (C : Type u) [AddCommGroup C] (i : ℤ) :
    Mono ((co C i).map (crossMap e X Y).op) := by
  obtain ⟨o,p,h⟩ := comparison X Y a b
  obtain ⟨_,_,hd,_,hc⟩ := h C
  let D := productSubspaces (thick X) (thick Y)
  obtain ⟨w,hw⟩ := ((Top03.Products.relativeEZ ℤ).2 e).quotient_homotopy
    (thick X) (thick Y) o p
  have hu : isoOnGroups (sumToUnion ℤ D) C := by
    have h := Ordinary.isoOfEquiv w C
    rw [hw] at h
    exact h
  have h₁ := coIso _ i hu
  have h₂ := coIso _ i hd
  have h₃ : IsIso ((co C i).map (F.map (collapse X Y)).op) := coIso _ i hc
  have h₄ : IsIso ((co C i).map (e.shuffle (pt X) (pt Y)).op) := coIso _ i (Ordinary.isoOfEquiv
    (show HomotopyEquiv _ _ from ⟨e.shuffle (pt X) (pt Y),e.aw _ _,
      e.shuffle_aw _ _,e.aw_shuffle _ _⟩) C)
  let m := productPairMap (down X) (down Y)
  have he : (co C i).map (sumToUnion ℤ (axis X Y)).op ≫
      (co C i).map (sumChainMap ℤ m).op =
      (co C i).map (relativeMap sing (downProd X Y)).op ≫
        (co C i).map (sumToUnion ℤ D).op := by
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,sumChainMap_union]
    rfl
  have hm : Mono ((co C i).map (sumToUnion ℤ (axis X Y)).op) := mono_of_mono_fac he
  unfold crossMap
  simp only [op_comp,Functor.map_comp]
  infer_instance

open P202Specs.AlexanderWhitney (Diagonal)
section
variable {D E D' E' : N.{u}} {n p q : ℕ}

lemma tmLow (a : D ⟶ D') (b : E ⟶ E') (ha : ∀ k < p, a.f k = 0)
    (hb : ∀ k < q, b.f k = 0) (hn : n < p+q) :
    (tm a b).f n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext i
  change TensorProduct.map (a.f i.val.1).hom (b.f i.val.2).hom (z i) = 0
  have := i.property
  rcases lt_or_ge i.val.1 p with h|h
  · rw [ha _ h]; simp
  · rw [hb _ (by omega)]; simp

lemma extLow (a : D ⟶ D') (b : E ⟶ E') (ha : ∀ k < p, a.f k = 0)
    (hb : ∀ k < q, b.f k = 0) :
    (extN.map (tm a b)).f ((p+q : ℕ) - 1 : ℤ) = 0 := by
  by_cases h : p+q = 0
  · rw [h]
    exact (isZero_extend_X _ (degreeEmbedding 0) _
      (by intro k; change (0 : ℤ) + k ≠ (↑(0 : ℕ) : ℤ) - 1; omega)).eq_of_src _ _
  have e : (degreeEmbedding 0).f (p+q-1) = ((p+q : ℕ) - 1 : ℤ) := by
    change (0 : ℤ) + ↑(p+q-1) = _; omega
  change (extendMap _ _).f _ = _
  rw [extendMap_f _ _ e,tmLow a b ha hb (by omega),zero_comp,comp_zero]

open scoped Classical in
def entry (D E : N.{u}) (p q : ℕ) (x : D.X p) (y : E.X q) :
    (tot D E).X (p+q) :=
  (Pi.single (⟨(p,q),rfl⟩ : Diagonal (p+q)) (x ⊗ₜ[ℤ] y) :
    TensorTotal ℤ D E (p+q))

lemma tmEntry (a : D ⟶ D') (b : E ⟶ E') (x : D.X p) (y : E.X q) :
    (tm a b).f (p+q) (entry D E p q x y) =
      entry D' E' p q (a.f p x) (b.f q y) := by
  classical
  funext j
  let i : Diagonal (p+q) := ⟨(p,q),rfl⟩
  change TensorProduct.map (a.f j.val.1).hom (b.f j.val.2).hom
    ((Pi.single i (x ⊗ₜ[ℤ] y) : TensorTotal ℤ D E (p+q)) j) =
      (Pi.single i (a.f p x ⊗ₜ[ℤ] b.f q y) : TensorTotal ℤ D' E' (p+q)) j
  by_cases h : j = i
  · subst j; rw [Pi.single_eq_same,Pi.single_eq_same,TensorProduct.map_tmul]
  · simp [Pi.single_eq_of_ne h]

lemma tmTop (a : D ⟶ D') (b : E ⟶ E') (ha : ∀ k < p, a.f k = 0)
    (hb : ∀ k < q, b.f k = 0) (c : (tot D' E').X (p+q) →ₗ[ℤ] C)
    (hc : ∀ x y, c (entry D' E' p q (a.f p x) (b.f q y)) = 0)
    (z : (tot D E).X (p+q)) : c ((tm a b).f (p+q) z) = 0 := by
  classical
  let i : Diagonal (p+q) := ⟨(p,q),rfl⟩
  let t := (show TensorTotal ℤ D E (p+q) from z) i
  let l : D.X p ⊗[ℤ] E.X q →+ (tot D E).X (p+q) :=
    AddMonoidHom.single (fun j : Diagonal (p+q) => D.X j.val.1 ⊗[ℤ] E.X j.val.2) i
  have hz : (tm a b).f (p+q) z = (tm a b).f (p+q) (l t) := by
    funext j
    change TensorProduct.map (a.f j.val.1).hom (b.f j.val.2).hom (z j) =
      TensorProduct.map (a.f j.val.1).hom (b.f j.val.2).hom (l t j)
    by_cases h : j = i
    · subst j; exact congrArg (TensorProduct.map (a.f i.val.1).hom (b.f i.val.2).hom) (by change z i = (Pi.single i t : TensorTotal ℤ D E (p+q)) i; rw [Pi.single_eq_same])
    have hj := j.property
    by_cases h₁ : j.val.1 < p
    · rw [ha _ h₁]; simp
    have h₂ : j.val.2 < q := by
      by_contra! hn
      exact h (Subtype.ext (Prod.ext (show j.val.1 = p by omega) (show j.val.2 = q by omega)))
    rw [hb _ h₂]; simp
  rw [hz]
  induction t using TensorProduct.inductionOn with
  | add x y u v => simp only [map_add,u,v,add_zero]
  | tmul x y =>
    change c ((tm a b).f _ (entry D E p q x y)) = 0
    rw [tmEntry,hc]
end

abbrev πn (X : BasedSpace.{u}) := projection (chainFunctor ℤ ℤ) (pt X)
abbrev relI (X : BasedSpace.{u}) := P202.CohomologyExcisionMV.relativeExtensionIso ℤ (pt X)
attribute [local instance] P202.CohomologyExcisionMV.extend_preserves_finite_colimits
lemma relπ (X : BasedSpace.{u}) :
    extN.map (πn X) ≫ (relI X).hom = pr X :=
  PreservesCokernel.π_iso_hom extN (inclusion (chainFunctor ℤ ℤ) (pt X))

open private sectionOfRetract from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
lemma splitπ (X : BasedSpace.{u}) : ∃ r, r ≫ πn X = 𝟙 _ := by
  let P := pt X
  let s : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨X.point,rfl⟩)
  have hs : P.inclusion ≫ s = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (show x.val = X.point from x.property).symm
  obtain ⟨r,hr,_⟩ := sectionOfRetract P s hs
  refine ⟨extN.preimage ((relI X).hom ≫ r),extN.map_injective ?_⟩
  apply (cancel_mono (relI X).hom).mp
  rw [extN.map_comp,extN.map_preimage,Category.assoc,Category.assoc,relπ,
    show r ≫ pr X = 𝟙 _ from hr,Category.comp_id,extN.map_id,Category.id_comp]

open LinearizeSpec (S)
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {p q : ℕ}

/-- Data on raw chains through the degree of the letter. The map r compares
absolute chains, while g already projects to chains relative to the point. -/
structure Model (A : Type u) [AddCommGroup A] (p : ℕ) where
  U : SSet.{u}
  V : SSet.{u}
  r : Ordinary.R.obj V ⟶ complex ℤ ℤ (K A p).space
  equiv : ∃ e : HomotopyEquiv _ _, e.hom = r
  g : Ordinary.R.obj U ⟶ rc (S p)
  low : ∀ k < p, g.f k = 0
  cover : ∀ k ≤ p, ∀ v : V _⦋k⦌, ∃ (a : A) (f : BasedMap (S p) (K A p))
      (j : U ⟶ V) (t : U _⦋k⦌), EMLettersSpec.IsLetter a f ∧ j.app _ t = v ∧
        Ordinary.R.map j ≫ r ≫ πn (K A p) = g ≫ rp f

abbrev Model.d (m : Model A p) := m.r ≫ πn (K A p)

lemma Model.below (m : Model A p) (k : ℕ) (hk : k < p) : m.d.f k = 0 := by
  apply ModuleCat.hom_ext
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (m.V _⦋k⦌ →₀ ℤ)).ext
  intro v
  obtain ⟨a,f,j,t,_,rfl,h⟩ := m.cover k hk.le v
  have e := congrArg (fun l => HomologicalComplex.Hom.f l k) h
  rw [comp_f,comp_f (m.g),m.low k hk,zero_comp] at e
  have he := ConcreteCategory.congr_hom e (Finsupp.single t 1)
  rw [ConcreteCategory.comp_apply] at he
  change m.d.f k (Finsupp.mapDomain (j.app _) (Finsupp.single t 1)) = 0 at he
  rw [Finsupp.mapDomain_single] at he
  exact he

def realize (U : SSet.{u}) {X : BasedSpace.{u}} (h : SSet.toTop.obj U ≃ₜ X) :
    Ordinary.R.obj U ⟶ complex ℤ ℤ X.space :=
  Ordinary.R.map (sSetTopAdj.unit.app U) ≫ (chainFunctor ℤ ℤ).map (topMap h)

lemma realizeEq (U : SSet.{u}) {X : BasedSpace.{u}} (h : SSet.toTop.obj U ≃ₜ X) :
    extN.map (realize U (X := X) h ≫ πn X) ≫ (relI X).hom =
      cmp U ≫ sing.map (topMap h) ≫ pr X := by
  rw [extN.map_comp,Category.assoc,relπ,realize,extN.map_comp,Category.assoc]
  rfl

lemma realizeHE (U : SSet.{u}) {X : BasedSpace.{u}} (h : SSet.toTop.obj U ≃ₜ X) :
    ∃ e : HomotopyEquiv _ _, e.hom = realize U (X := X) h := by
  let i : SSet.toTop.obj U ≅ X.space := TopCat.isoOfHomeo h
  have hi : QuasiIso (Ordinary.includeN.app U) := by
    have : QuasiIso (Ordinary.fromN.app U) :=
      (U.homotopyEquivNormalizedChainComplex Ordinary.coeff.{u}).quasiIso_inv
    change QuasiIso (Ordinary.fromN.app U ≫ Ordinary.rawIso.hom.app U)
    infer_instance
  have hu := (quasiIso_iff_comp_left (Ordinary.includeN.app U)
    (Ordinary.R.map (sSetTopAdj.unit.app U))).mp (Ordinary.compareQuasi U)
  have hx := Ordinary.rawProjective U
  have hy := Ordinary.rawProjective (TopCat.toSSet.obj (SSet.toTop.obj U))
  obtain ⟨e,he⟩ := (@ChainComplex.quasiIso_iff_of_projective _ _ _ _ _ hx hy _).mp hu
  exact ⟨e.trans (HomotopyEquiv.ofIso ((chainFunctor ℤ ℤ).mapIso i)),
    congrArg (fun a => a ≫ (chainFunctor ℤ ℤ).map i.hom) he⟩

open private generator from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereMoore
open Linearize (sphereHomeo sphereStep orientedCube)
/-- Use singular simplices directly at level zero. In positive degrees use
the oriented sphere with a single nonbasepoint simplex in its top degree. -/
lemma modelExists (A : Type u) [AddCommGroup A] (p : ℕ) : Nonempty (Model A p) := by
  cases p with
  | zero =>
    let U := TopCat.toSSet.obj (S.{u} 0).space
    let V := TopCat.toSSet.obj (K A 0).space
    refine ⟨⟨U,V,𝟙 _,⟨HomotopyEquiv.refl _,rfl⟩,πn (S 0),by intro k hk; omega,?_⟩⟩
    intro k hk v
    obtain rfl : k = 0 := by omega
    let z : S.{u} 0 := ULift.up (OrthogonalSpec.unit 0)
    let t := (simplexEquiv (S 0).space 0).symm (ContinuousMap.const _ z)
    obtain ⟨a,ha⟩ := (Linearize.levelZero A).2.surjective
      (simplexEquiv (K A 0).space 0 v (Convexity.StdSimplex.single 0))
    obtain ⟨f,hf⟩ := exists_letter A 0 a
    refine ⟨a,f,TopCat.toSSet.map (pointed f).map,t,hf,?_,?_⟩
    · apply (simplexEquiv (K A 0).space 0).injective
      rw [P202.SingularChains.simplexEquiv_postcomp]
      unfold t
      rw [Equiv.apply_symm_apply]
      apply ContinuousMap.ext
      intro r
      exact (hf z).trans (ha.trans
        (congrArg (simplexEquiv (K A 0).space 0 v) (Subsingleton.elim _ _)))
    · rw [Category.id_comp]
      exact (projection_map (chainFunctor ℤ ℤ) (pointed f)).symm
  | succ n =>
    obtain ⟨U,o,t,ht,_,hl,hm,_,e,he,_⟩ :=
      OrientedSphereModel.model sphereHomeo.{u} (fun j => (sphereStep j).point_eq)
        orientedCube (fun _ => rfl) (fun _ _ => rfl)
        n (Linearize.Simplex.chart (n+1)) Linearize.Simplex.chart_boundary
    let V := Linearize.Real.A A o
    let r := realize V (X := K A (n+1)) (modelHomeo A o e he)
    let g := realize U (X := S (n+1)) e ≫ πn (S (n+1))
    refine ⟨⟨U,V,r,realizeHE _ (X := K A (n+1)) _,g,?_,?_⟩⟩
    · intro k hk
      have h := sphere_low o e he k (hl k hk)
      rw [← realizeEq U (X := S (n+1)) e,comp_f] at h
      have h' : (extN.map g).f (k : ℤ) = 0 :=
        by
          have heq := congrArg (fun l => l ≫ (relI (S.{u} (n+1))).inv.f (k : ℤ)) h
          rw [Category.assoc,← comp_f,Iso.hom_inv_id,id_f,Category.comp_id,zero_comp] at heq
          exact heq
      have ek : (degreeEmbedding 0).f k = (k : ℤ) := by change (0 : ℤ) + k = k; omega
      change (extendMap g _).f _ = _ at h'
      rw [extendMap_f _ _ ek,← Category.assoc] at h'
      simpa using congrArg (fun l => ((Ordinary.R.obj U).extendXIso _ ek).inv ≫ l ≫
        ((rc (S (n+1))).extendXIso _ ek).hom) h'
    · intro k hk v
      have hv : ∃ (a : A) (w : U _⦋k⦌), (Linearize.Real.letter A o a).app _ w = v := by
        rcases hk.eq_or_lt with rfl|lt
        · obtain ⟨a,ha⟩ := (generator (B := A) ht hm).surjective v
          exact ⟨a,t,ha⟩
        · refine ⟨0,LinearizeSpec.star o _,?_⟩
          apply Finsupp.ext
          intro x
          exact (x.property (hl k lt x.val)).elim
      obtain ⟨a,w,hw⟩ := hv
      obtain ⟨f,hf⟩ := exists_letter A (n+1) a
      refine ⟨a,f,Linearize.Real.letter A o a,w,hf,hw,extN.map_injective ?_⟩
      apply (cancel_mono (relI (K A (n+1))).hom).mp
      rw [extN.map_comp,Category.assoc,extN.map_comp g,
        Category.assoc,show extN.map (rp f) ≫ (relI _).hom =
          (relI _).hom ≫ OrdinarySpec.push f from
          (P202.CohomologyExcisionMV.relativeExtensionIso_natural ℤ (pointed f)).symm,
        ← Category.assoc (extN.map g)]
      unfold r g
      rw [realizeEq,realizeEq]
      simpa only [Category.assoc] using! letter_square A o e he a f hf

lemma entryAdd {D E : N.{u}} (x x' : D.X p) (y y' : E.X q) :
    entry D E p q (x+x') y = entry D E p q x y + entry D E p q x' y ∧
    entry D E p q x (y+y') = entry D E p q x y + entry D E p q x y' := by
  classical
  constructor <;> unfold entry <;> simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
    Pi.single_add]

lemma Model.induct (m : Model A p) (P : (rc (K A p)).X p → Prop)
    (add : ∀ x y, P x → P y → P (x+y))
    (single : ∀ a f, EMLettersSpec.IsLetter a f → ∀ t,
      P ((m.g ≫ rp f).f p t)) (x : (Ordinary.R.obj m.V).X p) : P (m.d.f p x) := by
  change P (m.d.f p (show m.V _⦋p⦌ →₀ ℤ from x))
  generalize (show m.V _⦋p⦌ →₀ ℤ from x) = z
  induction z using Finsupp.induction_linear with
  | zero =>
    obtain ⟨f,hf⟩ := exists_letter A p 0
    simpa only [map_zero] using single _ f hf 0
  | add z w hz hw => rw [map_add]; exact add _ _ hz hw
  | single v l =>
    obtain ⟨a,f,j,t,hf,rfl,h⟩ := m.cover p le_rfl v
    have e := single a f hf (Finsupp.single t l)
    rw [← h,comp_f,ConcreteCategory.comp_apply] at e
    change P (m.d.f p (Finsupp.mapDomain (j.app _) (Finsupp.single t l))) at e
    rw [Finsupp.mapDomain_single] at e
    exact e

lemma topVanish (m : Model A p) (n : Model B q)
    (c : (tot (rc (K A p)) (rc (K B q))).X (p+q) →ₗ[ℤ] C)
    (h : ∀ a b f g, EMLettersSpec.IsLetter a f → EMLettersSpec.IsLetter b g →
      ∀ z, c ((tm (m.g ≫ rp f) (n.g ≫ rp g)).f (p+q) z) = 0)
    (z : (tot (Ordinary.R.obj m.V) (Ordinary.R.obj n.V)).X (p+q)) :
    c ((tm m.d n.d).f (p+q) z) = 0 := by
  apply tmTop m.d n.d m.below n.below c _ z
  intro x y
  refine m.induct (fun a => c (entry _ _ p q a (n.d.f q y)) = 0) ?_ ?_ x
  · intro a b ha hb
    rw [(entryAdd a b (n.d.f q y) (n.d.f q y)).1,map_add,ha,hb,add_zero]
  intro a f hf t
  refine n.induct (fun b => c (entry _ _ p q ((m.g ≫ rp f).f p t) b) = 0) ?_ ?_ y
  · intro u v hu hv
    rw [(entryAdd ((m.g ≫ rp f).f p t) ((m.g ≫ rp f).f p t) u v).2,map_add,hu,hv,add_zero]
  intro b g hg w
  rw [← tmEntry]
  exact h a b f g hf hg _

/-- After dualizing, the split projection and the comparison homotopy
equivalence both induce injections on cohomology. -/
lemma modelMono (m : Model A p) (n : Model B q) (C : Type u) [AddCommGroup C] (i : ℤ) :
    Mono ((co C i).map (extN.map (tm m.d n.d)).op) := by
  obtain ⟨a,ha⟩ := m.equiv
  obtain ⟨b,hb⟩ := n.equiv
  obtain ⟨e,he⟩ := tensorEquiv a b
  rw [ha,hb] at he
  obtain ⟨s,hs⟩ := splitπ (K A p)
  obtain ⟨t,ht⟩ := splitπ (K B q)
  have eq : tm s t ≫ tm (πn (K A p)) (πn (K B q)) = 𝟙 _ := by
    unfold tm
    rw [totalTensorMap_comp,hs,ht,totalTensorMap_id]
  have sec : (co C i).map (extN.map (tm (πn (K A p)) (πn (K B q)))).op ≫
      (co C i).map (extN.map (tm s t)).op = 𝟙 _ := by
    rw [← Functor.map_comp,← op_comp,← extN.map_comp,eq,extN.map_id,op_id,CategoryTheory.Functor.map_id]
  have := mono_of_mono_fac sec
  have hi : IsIso ((co C i).map (extN.map e.hom).op) :=
    coIso _ i (Ordinary.isoOfEquiv (nonnegativeExtendHomotopyEquiv ℤ e) C)
  have hd : tm m.d n.d = e.hom ≫ tm (πn (K A p)) (πn (K B q)) := by
    rw [he]; exact (totalTensorMap_comp ℤ _ _ _ _).symm
  rw [hd,extN.map_comp,op_comp,Functor.map_comp]
  infer_instance

def valueN {D : N.{u}} (n : ℕ) (x : (dual (extN.obj D) C).X (n : ℤ)) :
    D.X n →ₗ[ℤ] C :=
  (show (extN.obj D).X (n : ℤ) →ₗ[ℤ] C from x).comp
    (D.extendXIso (degreeEmbedding 0) (show (degreeEmbedding 0).f n = (n : ℤ) by
      change (0 : ℤ) + n = n; omega)).inv.hom

lemma valueZero {D E : N.{u}} (f : D ⟶ E) (n : ℕ)
    (x : (dual (extN.obj E) C).X (n : ℤ)) :
    (pre (extN.map f) C).f (n : ℤ) x = 0 ↔
      ∀ z, valueN (C := C) (D := E) n x (f.f n z) = 0 := by
  have hn : (degreeEmbedding 0).f n = (n : ℤ) := by change (0 : ℤ) + n = n; omega
  let a := D.extendXIso (degreeEmbedding 0) hn
  let b := E.extendXIso (degreeEmbedding 0) hn
  have eq (z : D.X n) :
      (show (extN.obj D).X (n : ℤ) →ₗ[ℤ] C from (pre (extN.map f) C).f (n : ℤ) x)
        (a.inv z) = valueN (C := C) (D := E) n x (f.f n z) := by
    apply congrArg (show (extN.obj E).X (n : ℤ) →ₗ[ℤ] C from x)
    change (a.inv ≫ (extendMap f (degreeEmbedding 0)).f (n : ℤ)) z = (f.f n ≫ b.inv) z
    rw [extendMap_f _ _ hn,Iso.inv_hom_id_assoc]
  constructor
  · intro h z
    rw [← eq,h]; rfl
  · intro h
    apply LinearMap.ext
    intro t
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective a.inv).mp inferInstance t
    exact (eq z).trans (h z)

lemma cycleZero {D E : Ch.{u}} (f : D ⟶ E) (i : ℤ) (z : (dual E C).cycles i)
    (h : (pre f C).f i ((dual E C).iCycles i z) = 0) :
    (co C i).map f.op ((dual E C).homologyπ i z) = 0 := by
  have hz : cyclesMap (pre f C) i z = 0 := by
    apply (ModuleCat.mono_iff_injective ((dual D C).iCycles i)).mp inferInstance
    rw [map_zero]
    change (cyclesMap (pre f C) i ≫ _) z = _
    rw [cyclesMap_i]; exact h
  change ((dual E C).homologyπ i ≫ homologyMap (pre f C) i) z = _
  rw [homologyπ_naturality,ConcreteCategory.comp_apply,hz,map_zero]

lemma detectTensor (m : Model A p) (n : Model B q)
    (x : (co C ((p+q : ℕ) : ℤ)).obj (op (extN.obj (tot (rc (K A p)) (rc (K B q))))))
    (hx : ∀ (a : A) (b : B) (f : BasedMap (S p) (K A p)) (g : BasedMap (S q) (K B q)),
      EMLettersSpec.IsLetter a f → EMLettersSpec.IsLetter b g →
      (co C ((p+q : ℕ) : ℤ)).map (extN.map (tm (rp f) (rp g))).op x = 0) : x = 0 := by
  let i : ℤ := (p+q : ℕ)
  let D := extN.obj (tot (rc (K A p)) (rc (K B q)))
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((dual D C).homologyπ i)).mp inferInstance x
  have := modelMono m n C i
  apply (ModuleCat.mono_iff_injective ((co C i).map (extN.map (tm m.d n.d)).op)).mp inferInstance
  rw [map_zero]
  apply cycleZero
  apply (valueZero _ (p+q) _).mpr
  refine topVanish m n _ ?_
  intro a b f g hf hg
  have h := vanish (extN.map (tm m.g n.g)) (extN.map (tm (rp f) (rp g))) i (i-1)
    (by simp) (extLow _ _ m.low n.low) z (hx a b f g hf hg)
  rw [← extN.map_comp,show tm m.g n.g ≫ tm (rp f) (rp g) =
    tm (m.g ≫ rp f) (n.g ≫ rp g) from totalTensorMap_comp ℤ _ _ _ _] at h
  exact (valueZero _ (p+q) _).mp h

theorem detect : EMSmashDetectionSpec.detect.{u} := by
  intro A B C _ _ _ p q x y h
  obtain ⟨e⟩ := Top03.Products.quotientEZ_exists.{0,u} ℤ
  obtain ⟨m⟩ := modelExists A p
  obtain ⟨n⟩ := modelExists B q
  let i : ℤ := (p+q : ℕ)
  let d := crossMap e (K A p) (K B q)
  have := crossMono e _ _ (cells A p) (cells B q) C i
  apply sub_eq_zero.mp
  apply (ModuleCat.mono_iff_injective ((co C i).map d.op)).mp inferInstance
  rw [map_zero]
  apply detectTensor m n
  intro a b f g hf hg
  have he : (co C i).map (OrdinarySpec.push (sm f g)).op (x-y) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact h a b f g hf hg (sm f g) (fun _ _ => rfl)
  change ((co C i).map d.op ≫ (co C i).map (extN.map (tm (rp f) (rp g))).op) (x-y) = 0
  unfold d
  rw [← Functor.map_comp,← op_comp,crossNat,op_comp,Functor.map_comp,
    ConcreteCategory.comp_apply,he,map_zero]

end IndexGeometry.TOP05.EMSmashDetection

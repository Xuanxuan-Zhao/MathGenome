import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PageProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
universe u
namespace IndexGeometry.TOP05.Multiplicative
open Cohomology Couples IncidenceSpec PageProducts Incidence SpaceBridge
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

section
variable {A B C D : Couple.{u}} (M : Couples.Comparison C D) (μ : Pairing A B C)

def post : Pairing A B D := fun {_ _ k _ _ l} d w =>
  { toFun := fun x => (M.g k l).comp (μ d w x)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp }

lemma postRule (r : Rule μ) : Rule (post M μ) where
  cycles t _ _ _ _ _ _ d w _ _ hx hy := M.cycles (r.cycles t d w hx hy)
  arrow t p q k n m l a b c d w i j h x y hx hy := by
    obtain ⟨z,z',hz,hz',ax,ay,v,hv,eq⟩ := r.arrow t d w i j h hx hy
    refine ⟨z,z',hz,hz',ax,ay,M.f c (l+1) v,?_,?_⟩
    · have g := M.down hv; rw [M.ck] at g; exact g
    · rw [← M.cj,eq,map_add,mapSign]
      rfl
end

variable {X W : FinCW.{u}} {T : Theory.{u}} {hp : IsObject pt.{u}}
  (R : RingData T hp)

lemma skeletonSucc (X : FinCW) (n : ℕ) : skeletonLT X.X (n+1) = skeleton X.X n := by
  unfold skeletonLT skeleton
  simp only [Int.ofNat_le,Nat.lt_succ_iff]

lemma diagonal (X : FinCW.{u}) : Nonempty (Diagonal X) := by
  obtain ⟨W,e,F⟩ := ProductCW.model X X
  let d : C(X.X,W.X) := ⟨fun x => e.symm (x,x),e.symm.continuous.comp
    (continuous_id.prodMk continuous_id)⟩
  obtain ⟨f,hf,⟨H⟩⟩ := Cellular.relativeCellular (Ordinary.CW.bot X.X) d
    (fun _ _ h => (Ordinary.CW.noCell h.1).elim)
  refine ⟨⟨W,e,F,⟨f,?_⟩,⟨H.toHomotopy.symm⟩⟩⟩
  rintro (_|n)
  · simp [skeletonLT]
  · rw [skeletonSucc X,skeletonSucc W]
    exact hf n

abbrev diagMap (D : ∀ X : FinCW.{u}, Geometry X) (δ : Diagonal X) :=
  Classical.choice (induced (D X) (D δ.W) δ.f)

def internalPair (D : ∀ X : FinCW.{u}, Geometry X) (δ : Diagonal X) :
    Pairing (coCouple (D X) T).C (coCouple (D X) T).C (coCouple (D X) T).C :=
  post (coComparison (diagMap D δ) T)
    (pairing R.toExternal δ.filt (D X) (D X) (D δ.W))

lemma internalRule (D : ∀ X : FinCW.{u}, Geometry X) (δ : Diagonal X) :
    Rule (internalPair R D δ) :=
  postRule _ _ (rule _ _ _ _ _)

lemma internalDescent (D : ∀ X : FinCW.{u}, Geometry X) (δ : Diagonal X)
    (S : Sequence (coCouple (D X) T).C) :
    Nonempty (Descent (internalPair R D δ) S S S) :=
  descent S S S (internalRule R D δ)

lemma internalFormula (D : ∀ X : FinCW.{u}, Geometry X) (δ : Diagonal X)
    (ε : ℕ → ℤˣ) (hε : ∀ X, BoundaryDegrees (D X) ε) :
    Internal R D (fun X => coPage (D X) ε T (hε X)) δ (internalPair R D δ) := by
  refine ⟨layers _,layers _,diagMap D δ,coNatural _ _ ε T _ _ _,?_⟩
  intro p q k n m l d w x y
  exact ⟨fitsLayer δ.filt _ _ _ d,x,y,_,HEq.rfl,HEq.rfl,HEq.rfl,rfl⟩


abbrev ComparisonMap (X : FinCW.{u}) :=
  Chains.cellularIntegral X.X ⟶ OrdinarySpec.sing.obj (TopCat.of X.X)

def Compares (c : ∀ X : FinCW.{u}, ComparisonMap X) : Prop :=
  (∀ X (M : Type u) [AddCommGroup M], OrdinarySpec.isoOnGroups (c X) M) ∧
  ∀ (X Y : FinCW.{u}) (f : CellularMap X.X Y.X),
    Nonempty (Homotopy (cellMap (B := X) (F := Y) f ≫ c Y)
      (c X ≫ OrdinarySpec.sing.map (TopCat.ofHom f.map)))

def cellularComparison (X : FinCW.{u}) : ComparisonMap X :=
  Ordinary.CW.E.map (Ordinary.CW.emptyMap X.X)

lemma compares : Compares cellularComparison.{u} := by
  constructor
  · intro X A _
    exact Ordinary.CW.absIso (Homotopy.refl (Ordinary.CW.emptyMap X.X)) A
  intro X Y f
  obtain ⟨h⟩ := Ordinary.CW.emptyNat f
  have v := h.symm.extend (P202Specs.SingularChains.degreeEmbedding 0)
  change Nonempty (Homotopy
    (Ordinary.CW.E.map (Ordinary.CW.cMap f) ≫ Ordinary.CW.E.map (Ordinary.CW.emptyMap Y.X))
    (Ordinary.CW.E.map (Ordinary.CW.emptyMap X.X) ≫ Ordinary.CW.E.map (Ordinary.CW.sMap f)))
  rw [← Functor.map_comp,← Functor.map_comp]
  exact ⟨v⟩

open private intoK smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open scoped unitInterval

def smashDiagonal (A : CW.{u}) : Test A A A := by
  letI := A.property.1.1
  exact ⟨⟨fun x => smashPoint _ _ x x,
    (smashQ A.val A.val).continuous.comp
      (@intoK.{u} A.val (A.val × A.val) _ instTopologicalSpaceProd _
        (fun x => (x,x)) (continuous_id.prodMk continuous_id))⟩,rfl⟩

lemma smashCongr {A B C D : BasedSpace.{u}} (a : BasedMap A C) (b : BasedMap B D)
    {x x' : A} {y y' : B} (h : smashPoint A B x y = smashPoint A B x' y') :
    smashPoint C D (a x) (b y) = smashPoint C D (a x') (b y') := by
  let F (p : A × B) := smashPoint C D (a p.1) (b p.2)
  have base (p : A × B) (hp : p.1 = A.point ∨ p.2 = B.point) :
      F p = (smash C D).point :=
    smashBase (hp.imp (fun e => (congrArg a e).trans a.point_eq)
      (fun e => (congrArg b e).trans b.point_eq))
  let g : smash A B → smash C D := Quot.lift F
    (fun p q h => (base p h.1).trans (base q h.2).symm)
  exact congrArg g h

abbrev plus {X Y : FinCW.{u}} (f : C(X.X,Y.X)) :=
  TheoriesSpec.plusMap (A := TopCat.of X.X) (X := TopCat.of Y.X) f

lemma plusHom {X Y : FinCW.{u}} {f g : C(X.X,Y.X)} (h : f.Homotopic g) :
    (plus (X := X) (Y := Y) f).hom.HomotopicRel (plus (X := X) (Y := Y) g).hom
      {(Spaces.plus (TopCat.of X.X)).point} := by
  obtain ⟨H⟩ := h
  let F : C(I × (X.X ⊕ (PUnit : Type u)), Y.X ⊕ (PUnit : Type u)) :=
    ⟨fun z => Sum.elim (fun x => .inl (H (z.1,x))) Sum.inr z.2,
      ((continuous_sumElim.mpr ⟨continuous_inl.comp H.continuous,
        continuous_inr.comp continuous_snd⟩).comp
          Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,x|x⟩ <;> rfl)⟩
  refine ⟨{ toFun := F, continuous_toFun := F.continuous, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · rintro (x|x)
    · exact congrArg Sum.inl (H.map_zero_left x)
    · rfl
  · rintro (x|x)
    · exact congrArg Sum.inl (H.map_one_left x)
    · rfl
  · rintro t x rfl
    rfl

def full (G : Geometry X) (p : ℤ) : Rel X :=
  ⟨Set.univ,sk X (p-1),Set.subset_univ _,by
    obtain ⟨m,h⟩ := AHSS.fullSk X
    rw [Set.Subset.antisymm (h m le_rfl) (Set.subset_univ _)]
    exact subSk X m,subSk X (p-1),G.Q p⟩

def layerInc (G : Geometry X) (p : ℤ) : Inc (layer G p) (full G p) :=
  ⟨Set.subset_univ _,rfl,(G.co p).f,G.cf p⟩

variable (D : ∀ X : FinCW.{u}, Geometry X) (δ : Diagonal X)

lemma fitsFull {p q k : ℤ} (d : k = p+q) :
    Fits δ.e (full (D X) p) (full (D X) q) (full (D δ.W) k) :=
  ⟨(fitsLayer δ.filt (D X) (D X) (D δ.W) d).1,fun _ _ _ _ => ⟨trivial,trivial⟩⟩

abbrev strictDiag : C(X.X,δ.W.X) :=
  ⟨fun x => δ.e.symm (x,x),δ.e.symm.continuous.comp (continuous_id.prodMk continuous_id)⟩

abbrev absMap (k : ℤ) := (AHSS.projection (D δ.W) k).comp
  (plus (X := X) (Y := δ.W) (strictDiag δ))

lemma projEq (G : Geometry X) (p : ℤ) (x : X.X) :
    AHSS.projection G p (.inl x) = (G.Q p).atPt ⟨x,trivial⟩ := G.proj p x

lemma absCoords {p q k : ℤ} (d : k = p+q)
    {g : Test ((D δ.W).Q k).obj ((D X).Q p).obj ((D X).Q q).obj}
    (h : Coords (fitsFull D δ d) g) (z : (AHSS.whole (D X)).val) :
    g (absMap D δ k z) = smashPoint _ _
      (AHSS.projection (D X) p z) (AHSS.projection (D X) q z) := by
  rcases z with x|⟨⟩
  · change g (AHSS.projection (D δ.W) k (.inl (δ.e.symm (x,x)))) =
      smashPoint _ _ (AHSS.projection (D X) p (.inl x)) (AHSS.projection (D X) q (.inl x))
    rw [projEq,projEq,projEq]
    have v := h ⟨δ.e.symm (x,x),trivial⟩
    change (_ → g _ = _) ∧ _ at v
    by_cases h₁ : x ∈ sk X (p-1)
    · refine (v.1 (.inl ?_)).trans (smashBase (.inl (((D X).Q p).base _ |>.mpr h₁))).symm
      simpa [full] using h₁
    by_cases h₂ : x ∈ sk X (q-1)
    · refine (v.1 (.inr ?_)).trans (smashBase (.inr (((D X).Q q).base _ |>.mpr h₂))).symm
      simpa [full] using h₂
    have hx : (δ.e (δ.e.symm (x,x))).1 = x := by simp
    have hy : (δ.e (δ.e.symm (x,x))).2 = x := by simp
    refine (v.2 (hx.symm ▸ h₁) (hy.symm ▸ h₂)).trans ?_
    exact congrArg₂ (smashPoint _ _)
      (congrArg ((D X).Q p).atPt (Subtype.ext hx))
      (congrArg ((D X).Q q).atPt (Subtype.ext hy))
  · exact ((g.comp (absMap D δ k)).point_eq).trans
      (smashBase (.inl (AHSS.projection (D X) p).point_eq)).symm

lemma pullAbsolute (k l : ℤ) (z : T.H l ((D δ.W).Q k).obj) :
    pull T l (AHSS.whole (D X)) ((D X).Q k).obj (AHSS.projection (D X) k)
      (pull T l ((D X).Q k).obj ((D δ.W).Q k).obj ((diagMap D δ).q k) z) =
    pull T l (AHSS.whole (D X)) ((D δ.W).Q k).obj (absMap D δ k) z := by
  have e : ((diagMap D δ).q k).comp (AHSS.projection (D X) k) =
      (AHSS.projection (D δ.W) k).comp (plus (X := X) (Y := δ.W) δ.f.map) := by
    refine BasedMap.ext (onPiece (fullPiece X) _ _ ?_)
    intro x
    change (diagMap D δ).q k (AHSS.projection (D X) k (.inl x.val)) =
      AHSS.projection (D δ.W) k (.inl (δ.f.map x.val))
    rw [projEq, (diagMap D δ).eqQ,projEq]
  rw [← pullComp,e,absMap,pullComp T l (X := AHSS.whole (D δ.W)),
    pullComp T l (X := AHSS.whole (D δ.W))]
  exact DFunLike.congr_fun (T.homotopy l (X := AHSS.whole (D X)) (Y := AHSS.whole (D δ.W))
    _ _ (plusHom (X := X) (Y := δ.W) δ.hom)) _

lemma limitProduct (ε : ℕ → ℤˣ) (hε : BoundaryDegrees (D X) ε) :
    Limit R (coPage (D X) ε T hε) (internalPair R D δ) := by
  refine ⟨smashDiagonal _,fun _ => rfl,?_⟩
  intro p q k n m l d w x y
  let Z := R.mul (fitsFull D δ d) w x y
  refine ⟨(coComparison (diagMap D δ) T).f k l Z,?_,?_⟩
  · refine (pullAbsolute (T := T) D δ k l Z).trans ?_
    obtain ⟨g,hg,h⟩ := R.relative (fitsFull D δ d)
    unfold Z
    rw [h w]
    refine R.natural (D := AHSS.whole (D X)) (D' := ((D δ.W).Q k).obj)
      (A := AHSS.whole (D X)) (B := AHSS.whole (D X))
      (A' := ((D X).Q p).obj) (B' := ((D X).Q q).obj)
      (smashDiagonal _) g (AHSS.projection (D X) p) (AHSS.projection (D X) q)
      (absMap D δ k) ?_ w x y
    intro z a b eq
    exact (absCoords D δ d hg z).trans
      (smashCongr (AHSS.projection (D X) p) (AHSS.projection (D X) q) eq)
  · refine ((coComparison (diagMap D δ) T).cj k l Z).symm.trans ?_
    exact congrArg ((coComparison (diagMap D δ) T).g k l)
      (R.restrict (layerInc (D X) p) (layerInc (D X) q) (layerInc (D δ.W) k)
        (fitsLayer δ.filt (D X) (D X) (D δ.W) d) (fitsFull D δ d) w x y)

section Prism
open HomologicalComplex P202Specs.SingularChains
open IndexGeometry.TOP05.Ordinary.CW
attribute [local instance] Q_iso π_iso

lemma retractComparison (Y : FinCW.{u}) :
    ∃ e : HomotopyEquiv (Chains.cellularIntegral Y.X) (OrdinarySpec.sing.obj (TopCat.of Y.X)),
      e.hom = cellularComparison Y := by
  let t := (HomotopyEquiv.ofIso (asIso (Q (bot Y.X)))).trans
    ((cmp (bot Y.X)).e.trans (HomotopyEquiv.ofIso (asIso (π (bot Y.X))).symm))
  exact (homotopyEquivalences_extendMap_iff (emptyMap Y.X) (degreeEmbedding 0)).mpr
    t.homotopyEquivalences_hom

lemma cellularPrism {Y : FinCW.{u}} (f g : CellularMap X.X Y.X)
    (h : f.map.Homotopic g.map) :
    Nonempty (Homotopy (cellMap (B := X) (F := Y) f) (cellMap (B := X) (F := Y) g)) := by
  obtain ⟨H⟩ := h
  obtain ⟨s⟩ := P202.PrismHomotopy.ordinary ℤ ℤ (X := TopCat.of X.X) (Y := TopCat.of Y.X)
    (f := TopCat.ofHom f.map) (g := TopCat.ofHom g.map) H
  obtain ⟨a⟩ := compares.2 X Y f
  obtain ⟨b⟩ := compares.2 X Y g
  obtain ⟨e,he⟩ := retractComparison Y
  have v := (a.trans (s.symm.compLeft (cellularComparison X))).trans b.symm
  rw [← he] at v
  have w := v.compRight e.inv
  simp only [Category.assoc] at w
  exact ⟨((e.homotopyHomInvId.compLeftId _).symm.trans w).trans
    (e.homotopyHomInvId.compLeftId _)⟩

lemma prismBoundary {Y : FinCW.{u}} (f g : CellularMap X.X Y.X)
    (h : f.map.Homotopic g.map) {p : ℤ} {M : Type u} [AddCommGroup M]
    (x : (Chains.cellularIntegral Y.X).X p →ₗ[ℤ] M)
    (hx : (Chains.cellularCochains Y.X M).d p (p+1) x = 0) :
    ∃ y, (Chains.cellularCochains X.X M).d (p-1) p y =
      x.comp (cellularM (B := X) (F := Y) f p) - x.comp (cellularM (B := X) (F := Y) g p) := by
  obtain ⟨H⟩ := cellularPrism (X := X) (Y := Y) f g h
  have eq := H.comm p
  rw [dNext_eq H.hom (show (ComplexShape.down ℤ).Rel p (p-1) by simp),
    prevD_eq H.hom (show (ComplexShape.down ℤ).Rel (p+1) p by simp)] at eq
  refine ⟨x.comp (H.hom (p-1) p).hom,?_⟩
  apply LinearMap.ext
  intro z
  have hz : x ((Chains.cellularIntegral Y.X).d (p+1) p (H.hom p (p+1) z)) = 0 :=
    congrArg (fun a : (Chains.cellularIntegral Y.X).X (p+1) →ₗ[ℤ] M => a (H.hom p (p+1) z)) hx
  change x (H.hom (p-1) p ((Chains.cellularIntegral X.X).d p (p-1) z)) =
    x ((cellMap (B := X) (F := Y) f).f p z) - x ((cellMap (B := X) (F := Y) g).f p z)
  rw [eq]
  change _ = x (H.hom (p-1) p ((Chains.cellularIntegral X.X).d p (p-1) z) +
    (Chains.cellularIntegral Y.X).d (p+1) p (H.hom p (p+1) z) + _) - _
  rw [map_add,map_add,hz,add_zero,add_sub_cancel_right]

lemma homotopicPull {Y : FinCW.{u}} {f g : CellularMap X.X Y.X}
    {G : Geometry X} {K : Geometry Y} (a : Induced G K f) (b : Induced G K g)
    (h : f.map.Homotopic g.map) {p n : ℤ} (x : (coCouple K T).C.E p n)
    (hx : Z (coCouple K T).C 1 p n x) :
    Couples.B (coCouple G T).C 1 p n
      ((coComparison a T).g p n x - (coComparison b T).g p n x) := by
  obtain ⟨ε,hε⟩ := coherentSigns.{u}
  let t := n-p
  have w : n = p+t := by unfold t; omega
  have hy := ((AHSS.coSecond (coPage K ε T (hε K)) p n t w x).1).mp hx
  apply ((AHSS.coSecond (coPage G ε T (hε G)) p n t w _).2).mpr
  rw [map_sub]
  change ∃ y, _ = coColumn G ε T p n t w (pull T n (G.L p).obj (K.L p).obj (a.l p) x) -
    coColumn G ε T p n t w (pull T n (G.L p).obj (K.L p).obj (b.l p) x)
  rw [coMap G K ε T a (mapDegrees G K a),coMap G K ε T b (mapDegrees G K b)]
  exact prismBoundary (X := X) (Y := Y) f g h _ hy
end Prism

open scoped Classical
def coord (G : Geometry X) (p : ℤ) (x : X.X) : (G.L p).obj.val :=
  if h : x ∈ sk X p then (G.L p).atPt ⟨x,h⟩ else (G.L p).obj.val.point

lemma coordBase (G : Geometry X) (p : ℤ) {x : X.X} (h : x ∈ sk X (p-1)) :
    coord G p x = (G.L p).obj.val.point := by
  unfold coord
  split
  · exact ((G.L p).base _).mpr h
  · rfl

lemma coordProduct {p q k : ℤ} (d : k = p+q)
    {g : Test ((D δ.W).L k).obj ((D X).L p).obj ((D X).L q).obj}
    (h : Coords (fitsLayer δ.filt (D X) (D X) (D δ.W) d) g) (z : sk δ.W k) :
    g (((D δ.W).L k).atPt z) = smashPoint _ _
      (coord (D X) p (δ.e z.val).1) (coord (D X) q (δ.e z.val).2) := by
  by_cases a : (δ.e z.val).1 ∈ sk X (p-1)
  · exact ((h z).1 (.inl a)).trans (smashBase (.inl (coordBase _ _ a))).symm
  by_cases b : (δ.e z.val).2 ∈ sk X (q-1)
  · exact ((h z).1 (.inr b)).trans (smashBase (.inr (coordBase _ _ b))).symm
  obtain ⟨i,j⟩ := (fitsLayer δ.filt (D X) (D X) (D δ.W) d).2 z.val z.property a b
  change (δ.e z.val).1 ∈ sk X p at i
  change (δ.e z.val).2 ∈ sk X q at j
  unfold coord
  rw [dite_eq_left i,dite_eq_left j]
  exact (h z).2 a b

lemma preProd {A B C E : CW.{u}} (g : Test C A B) (a : BasedMap E.val C.val)
    {n m l : ℤ} (w : l = n+m) (x : T.H n A) (y : T.H m B) :
    pull T l E C a (R.prod g w x y) = R.prod (D := E) (g.comp a) w x y := by
  have h := R.natural (D := E) (D' := C) (A := A) (A' := A) (B := B) (B' := B)
    (g.comp a) g (.id _) (.id _) a (fun _ _ _ e => e) w x y
  rw [T.identity,T.identity] at h
  exact h

def changeModel (γ : Diagonal X) : CellularMap X.X δ.W.X where
  map := ⟨fun x => δ.e.symm (γ.e (γ.f.map x)),δ.e.symm.continuous.comp
    (γ.e.continuous.comp γ.f.map.continuous)⟩
  skeletal n := by
    intro z hz
    let k := (n : ℤ)-1
    have v (Y : FinCW) : sk Y k = skeletonLT Y.X n := by simp [sk,k]
    rw [← v δ.W,δ.filt]
    change ∃ i j, _ ∧ (δ.e (δ.e.symm (γ.e (γ.f.map z)))).1 ∈ _ ∧
      (δ.e (δ.e.symm (γ.e (γ.f.map z)))).2 ∈ _
    rw [Homeomorph.apply_symm_apply]
    exact (γ.filt _ k).mp ((v γ.W).ge (γ.f.skeletal n hz))

lemma changeHom (γ : Diagonal X) : δ.f.map.Homotopic (changeModel δ γ).map := by
  let f : C(γ.W.X,δ.W.X) :=
    ⟨fun z => δ.e.symm (γ.e z),δ.e.symm.continuous.comp γ.e.continuous⟩
  have e : f.comp (strictDiag γ) = strictDiag δ := by
    ext x
    change δ.e.symm (γ.e (γ.e.symm (x,x))) = δ.e.symm (x,x)
    rw [Homeomorph.apply_symm_apply]
  have h : (f.comp γ.f.map).Homotopic (f.comp (strictDiag γ)) :=
    (ContinuousMap.Homotopic.refl f).comp γ.hom
  rw [e] at h
  exact δ.hom.trans h.symm

lemma changeProduct (γ : Diagonal X)
    (a : Induced (D X) (D δ.W) (changeModel δ γ))
    {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m)
    (x : (coCouple (D X) T).C.E p n) (y : (coCouple (D X) T).C.E q m) :
    (coComparison a T).g k l (pairing R.toExternal δ.filt (D X) (D X) (D δ.W) d w x y) =
      internalPair R D γ d w x y := by
  obtain ⟨f,hf,ef⟩ := R.relative (fitsLayer δ.filt (D X) (D X) (D δ.W) d)
  obtain ⟨g,hg,eg⟩ := R.relative (fitsLayer γ.filt (D X) (D X) (D γ.W) d)
  have e : f.comp (a.l k) = g.comp ((diagMap D γ).l k) := by
    refine BasedMap.ext (onPiece ((D X).L k) _ _ ?_)
    intro z
    change f (a.l k _) = g ((diagMap D γ).l k _)
    erw [a.eqL,(diagMap D γ).eqL,coordProduct D δ d hf,coordProduct D γ d hg]
    have u : δ.e ((changeModel δ γ).map z.val) = γ.e (γ.f.map z.val) :=
      δ.e.apply_symm_apply _
    simp only [u]
  change pull T l ((D X).L k).obj ((D δ.W).L k).obj (a.l k)
    (R.mul (fitsLayer δ.filt (D X) (D X) (D δ.W) d) w x y) =
    pull T l ((D X).L k).obj ((D γ.W).L k).obj ((diagMap D γ).l k)
    (R.mul (fitsLayer γ.filt (D X) (D X) (D γ.W) d) w x y)
  erw [ef w,eg w,preProd,preProd,e]

lemma cycleEarlier {C : Couple.{u}} {t : ℕ} (ht : 1 ≤ t) {p n : ℤ} {x : C.E p n}
    (h : Z C t p n x) : Z C 1 p n x := by
  induction t,ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact ih ((nested C t p n x).1 h)

lemma boundaryLater {C : Couple.{u}} {t : ℕ} (ht : 1 ≤ t) {p n : ℤ} {x : C.E p n}
    (h : Couples.B C 1 p n x) : Couples.B C t p n x := by
  induction t,ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact (nested C t p n x).2.1 ih

lemma independent (γ : Diagonal X) : Agree (internalPair R D δ) (internalPair R D γ) := by
  intro t ht p q k n m l d w x y hx hy
  obtain ⟨a⟩ := induced (D X) (D δ.W) (changeModel δ γ)
  have hz := (rule R.toExternal δ.filt (D X) (D X) (D δ.W)).cycles 1 d w
    (cycleEarlier ht hx) (cycleEarlier ht hy)
  have h := homotopicPull (diagMap D δ) a (changeHom δ γ) _ hz
  rw [changeProduct R D δ γ a d w x y] at h
  exact boundaryLater ht h

section Unit
abbrev constPt (X : FinCW.{u}) :=
  TheoriesSpec.plusMap (A := TopCat.of X.X) (X := TopCat.of (PUnit : Type u))
    (ContinuousMap.const _ PUnit.unit)

lemma unitLift (G : Geometry X) :
    ∃ b : BasedMap (G.Q 0).obj.val pt,
      b.comp (AHSS.projection G 0) = constPt X := by
  obtain ⟨c,h,_⟩ := AHSS.reversePiece (fullPiece X) (G.Q 0) (Set.Subset.refl _)
    (Set.Subset.refl _) (AHSS.emptySk X (by omega)) (AHSS.projection G 0)
    (fun x => G.proj 0 x.val)
  refine ⟨(constPt X).comp c,?_⟩
  exact congrArg (fun u => (constPt X).comp u) h

def unitLeft (A : CW.{u}) : Test A star A := by
  letI := A.property.1.1
  exact ⟨⟨fun z => smashPoint pt A.val (.inl PUnit.unit) z,
    (smashQ pt A.val).continuous.comp (@intoK.{u} A.val (pt × A.val) _ instTopologicalSpaceProd _
      (fun z => (.inl PUnit.unit,z)) (continuous_const.prodMk continuous_id))⟩, smashBase (.inr rfl)⟩

def unitRight (A : CW.{u}) : Test A A star := by
  letI := A.property.1.1
  exact ⟨⟨fun z => smashPoint A.val pt z (.inl PUnit.unit),
    (smashQ A.val pt).continuous.comp (@intoK.{u} A.val (A.val × pt) _ instTopologicalSpaceProd _
      (fun z => (z,.inl PUnit.unit)) (continuous_id.prodMk continuous_const))⟩, smashBase (.inl rfl)⟩

abbrev diagonalPair : C(X.X,X.X × X.X) :=
  ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩

abbrev components : C(X.X,X.X × X.X) :=
  ⟨fun x => δ.e (δ.f.map x),δ.e.continuous.comp δ.f.map.continuous⟩

lemma componentsHom : (components δ).Homotopic (diagonalPair (X := X)) := by
  let e : C(δ.W.X,X.X × X.X) := ⟨δ.e,δ.e.continuous⟩
  have a : e.comp (strictDiag δ) = diagonalPair (X := X) :=
    ContinuousMap.ext fun x => δ.e.apply_symm_apply (x,x)
  rw [← a]
  exact (ContinuousMap.Homotopic.refl e).comp δ.hom

lemma skParts {p : ℤ} {x : X.X} (hx : x ∈ sk X p) :
    ∃ i j, i+j ≤ p ∧ (components δ x).1 ∈ sk X i ∧ (components δ x).2 ∈ sk X j :=
  (δ.filt _ p).mp (δ.f.skeletal _ hx)

lemma nonnegSk {p : ℤ} {x : X.X} (hx : x ∈ sk X p) : 0 ≤ p :=
  le_of_not_gt fun h => AHSS.emptySk X h hx

def projectionCell (s : C(X.X × X.X,X.X)) (hs : ∀ z, s z = z.1 ∨ s z = z.2) :
    CellularMap X.X X.X where
  map := s.comp (components δ)
  skeletal n := by
    intro x hx
    let p := (n : ℤ)-1
    have e : sk X p = skeletonLT X.X n := by simp [p,sk]
    obtain ⟨i,j,h,hi,hj⟩ := skParts δ (x := x) (p := p) (e.ge hx)
    have := nonnegSk hi
    have := nonnegSk hj
    apply e.le
    change s (components δ x) ∈ sk X p
    rcases hs (components δ x) with h'|h' <;> rw [h']
    · exact monoSk (by omega) hi
    · exact monoSk (by omega) hj

lemma projIdentity {G : Geometry X} {f : CellularMap X.X X.X} (a : Induced G G f)
    (h : f.map.Homotopic (ContinuousMap.id _)) {p n : ℤ}
    {x : (coCouple G T).C.E p n} (hx : Z (coCouple G T).C 1 p n x) :
    Couples.B (coCouple G T).C 1 p n ((coComparison a T).g p n x - x) := by
  let b : Induced G G (CellularMap.id X.X) :=
    ⟨fun _ => .id _,fun _ => .id _,fun _ => .id _,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have e : (coComparison b T).g p n x = x :=
    DFunLike.congr_fun (T.identity n (G.L p).obj) x
  have v := homotopicPull a b h x hx
  rw [e] at v
  exact v

abbrev pr₁ : CellularMap X.X X.X :=
  projectionCell δ ⟨Prod.fst,continuous_fst⟩ (fun _ => .inl rfl)
abbrev pr₂ : CellularMap X.X X.X :=
  projectionCell δ ⟨Prod.snd,continuous_snd⟩ (fun _ => .inr rfl)

lemma vertexValue {G : Geometry X} (b : BasedMap (G.Q 0).obj.val pt)
    (hb : b.comp (AHSS.projection G 0) = constPt X) {x : X.X} (hx : x ∈ sk X 0) :
    (b.comp (G.co 0).f) (coord G 0 x) = Sum.inl PUnit.unit := by
  unfold coord
  rw [dite_eq_left hx]
  change b ((G.co 0).f _) = _
  rw [G.cf,← projEq]
  exact congrArg (fun f : BasedMap (AHSS.whole G).val pt => f (.inl x)) hb

lemma unitOnLayer {G : Geometry X} (b : BasedMap (G.Q 0).obj.val pt)
    (n : ℤ) (x : T.H n star) :
    Couples.j (coCouple G T).C 0 n (pull T n (G.Q 0).obj star b x) =
      pull T n (G.L 0).obj star (b.comp (G.co 0).f) x :=
  (pullComp T n (A := (G.L 0).obj) (X := (G.Q 0).obj) (Z := star) _ _ _).symm

lemma leftAction (b : BasedMap ((D X).Q 0).obj.val pt)
    (hb : b.comp (AHSS.projection (D X) 0) = constPt X)
    (a : Induced (D X) (D X) (pr₂ δ))
    {p n : ℤ} (x : (coCouple (D X) T).C.E p n) :
    internalPair R D δ (show p = 0+p by omega) (show n = 0+n by omega)
      (Couples.j (coCouple (D X) T).C 0 0 (pull T 0 ((D X).Q 0).obj star b R.one)) x =
    (coComparison a T).g p n x := by
  let d : p = 0+p := by omega
  let w : n = 0+n := by omega
  let G := D X
  let A := (G.L p).obj
  let B := (G.L 0).obj
  let C := ((D δ.W).L p).obj
  let v := b.comp (G.co 0).f
  obtain ⟨f,hf,ef⟩ := R.relative (fitsLayer δ.filt G G (D δ.W) d)
  rw [unitOnLayer]
  change pull T n A C ((diagMap D δ).l p)
    (R.mul (fitsLayer δ.filt G G (D δ.W) d) w (pull T 0 B star v R.one) x) = _
  rw [ef w]
  have e : ∀ z u y, f ((diagMap D δ).l p z) = smashPoint B.val A.val u y →
      unitLeft A (a.l p z) = smashPoint pt A.val (v u) y := by
    intro z u y he
    rcases casesPiece (G.L p) z with rfl|⟨t,rfl⟩
    · erw [(diagMap D δ).l p |>.point_eq, f.point_eq] at he
      rw [(a.l p).point_eq,(unitLeft A).point_eq]
      exact (smashBase (.inl v.point_eq)).symm.trans (smashCongr v (.id A.val) he)
    erw [(diagMap D δ).eqL,coordProduct D δ d hf] at he
    refine Eq.trans ?_ (smashCongr v (.id A.val) he)
    rw [a.eqL]
    change smashPoint pt A.val (.inl PUnit.unit) ((G.L p).atPt ⟨(components δ t.val).2,_⟩) =
      smashPoint pt A.val (v (coord G 0 (components δ t.val).1)) (coord G p (components δ t.val).2)
    obtain ⟨i,j,hij,hi,hj⟩ := skParts δ t.property
    by_cases h₀ : i ≤ 0
    · have h₁ := nonnegSk hi
      have h₂ : (components δ t.val).2 ∈ sk X p := monoSk (by omega) hj
      rw [show v (coord G 0 (components δ t.val).1) = _ from vertexValue b hb (monoSk h₀ hi)]
      unfold coord
      rw [dite_eq_left h₂]
    · have l : (components δ t.val).2 ∈ sk X (p-1) := monoSk (by omega) hj
      exact (smashBase (.inr (((G.L p).base _).mpr l))).trans
        (smashBase (.inr (coordBase G p l))).symm
  have r := R.natural (D := A) (D' := A) (A := B) (B := A) (A' := star) (B' := A)
    (f.comp ((diagMap D δ).l p)) (unitLeft A) v (.id _) (a.l p) e w R.one x
  rw [T.identity,R.leftUnit (unitLeft A) (fun _ => rfl)] at r
  exact (preProd R (A := B) (B := A) (C := C) (E := A) f ((diagMap D δ).l p) w
    (pull T 0 B star v R.one) x).trans r.symm

lemma rightAction (b : BasedMap ((D X).Q 0).obj.val pt)
    (hb : b.comp (AHSS.projection (D X) 0) = constPt X)
    (a : Induced (D X) (D X) (pr₁ δ))
    {p n : ℤ} (x : (coCouple (D X) T).C.E p n) :
    internalPair R D δ (show p = p+0 by omega) (show n = n+0 by omega)
      x (Couples.j (coCouple (D X) T).C 0 0 (pull T 0 ((D X).Q 0).obj star b R.one)) =
    (coComparison a T).g p n x := by
  let d : p = p+0 := by omega
  let w : n = n+0 := by omega
  let G := D X
  let A := (G.L p).obj
  let B := (G.L 0).obj
  let C := ((D δ.W).L p).obj
  let v := b.comp (G.co 0).f
  obtain ⟨f,hf,ef⟩ := R.relative (fitsLayer δ.filt G G (D δ.W) d)
  rw [unitOnLayer]
  change pull T n A C ((diagMap D δ).l p)
    (R.mul (fitsLayer δ.filt G G (D δ.W) d) w x (pull T 0 B star v R.one)) = _
  rw [ef w]
  have e : ∀ z u y, f ((diagMap D δ).l p z) = smashPoint A.val B.val y u →
      unitRight A (a.l p z) = smashPoint A.val pt y (v u) := by
    intro z u y he
    rcases casesPiece (G.L p) z with rfl|⟨t,rfl⟩
    · erw [(diagMap D δ).l p |>.point_eq, f.point_eq] at he
      rw [(a.l p).point_eq,(unitRight A).point_eq]
      exact (smashBase (.inr v.point_eq)).symm.trans (smashCongr (.id A.val) v he)
    erw [(diagMap D δ).eqL,coordProduct D δ d hf] at he
    refine Eq.trans ?_ (smashCongr (.id A.val) v he)
    rw [a.eqL]
    change smashPoint A.val pt ((G.L p).atPt ⟨(components δ t.val).1,_⟩) (.inl PUnit.unit) =
      smashPoint A.val pt (coord G p (components δ t.val).1) (v (coord G 0 (components δ t.val).2))
    obtain ⟨j,i,hij,hj,hi⟩ := skParts δ t.property
    by_cases h₀ : i ≤ 0
    · have h₁ := nonnegSk hi
      have h₂ : (components δ t.val).1 ∈ sk X p := monoSk (by omega) hj
      rw [show v (coord G 0 (components δ t.val).2) = _ from vertexValue b hb (monoSk h₀ hi)]
      unfold coord
      rw [dite_eq_left h₂]
    · have l : (components δ t.val).1 ∈ sk X (p-1) := monoSk (by omega) hj
      exact (smashBase (.inl (((G.L p).base _).mpr l))).trans
        (smashBase (.inl (coordBase G p l))).symm
  have r := R.natural (D := A) (D' := A) (A := A) (B := B) (A' := A) (B' := star)
    (f.comp ((diagMap D δ).l p)) (unitRight A) (.id _) v (a.l p) (fun z y u => e z u y) w x R.one
  rw [T.identity,R.rightUnit (unitRight A) (fun _ => rfl)] at r
  exact (preProd R (A := A) (B := B) (C := C) (E := A) f ((diagMap D δ).l p) w
    x (pull T 0 B star v R.one)).trans r.symm

def Associative {C : Couple.{u}} (μ : Pairing C C C) : Prop :=
  ∀ (t : ℕ), 1 ≤ t → ∀ {p q s n m r : ℤ} (x : C.E p n) (y : C.E q m) (z : C.E s r),
    Z C t p n x → Z C t q m y → Z C t s r z →
    Couples.B C t (p+q+s) (n+m+r)
      (μ rfl rfl (μ rfl rfl x y) z -
        μ (add_assoc p q s) (add_assoc n m r) x (μ rfl rfl y z))

lemma unital (ε : ℕ → ℤˣ) (hε : BoundaryDegrees (D X) ε)
    (ha : Associative (internalPair R D δ)) :
    Unital R (coPage (D X) ε T hε) (internalPair R D δ) := by
  obtain ⟨b,hb⟩ := unitLift (D X)
  refine ⟨pull T 0 ((D X).Q 0).obj star b R.one,?_,fun _ => Bj _,?_,ha⟩
  · exact (pullComp T 0 (A := AHSS.whole (D X)) (X := ((D X).Q 0).obj) (Z := star)
      (AHSS.projection (D X) 0) b R.one).symm.trans
      (congrArg (fun f => pull T 0 (AHSS.whole (D X)) star f R.one) hb)
  intro t ht p n x hx
  obtain ⟨a⟩ := induced (D X) (D X) (pr₂ δ)
  obtain ⟨c⟩ := induced (D X) (D X) (pr₁ δ)
  have h₂ : (pr₂ δ).map.Homotopic (ContinuousMap.id _) :=
    (ContinuousMap.Homotopic.refl (⟨Prod.snd,continuous_snd⟩ : C(X.X × X.X,X.X))).comp
      (componentsHom δ)
  have h₁ : (pr₁ δ).map.Homotopic (ContinuousMap.id _) :=
    (ContinuousMap.Homotopic.refl (⟨Prod.fst,continuous_fst⟩ : C(X.X × X.X,X.X))).comp
      (componentsHom δ)
  erw [leftAction R D δ b hb a x,rightAction R D δ b hb c x]
  exact ⟨boundaryLater ht (projIdentity a h₂ (cycleEarlier ht hx)),
    boundaryLater ht (projIdentity c h₁ (cycleEarlier ht hx))⟩
end Unit

section Triple
variable {Y V : FinCW.{u}}

abbrev L (X : FinCW.{u}) (p : ℤ) := ((D X).L p).obj

lemma productTest {e : V.X ≃ₜ X.X × Y.X} (F : Filtered X Y V e)
    {p q k : ℤ} (d : k = p+q) :
    ∃ f : Test (L D V k) (L D X p) (L D Y q),
      (∀ z : sk V k, f (((D V).L k).atPt z) = smashPoint _ _
        (coord (D X) p (e z.val).1) (coord (D Y) q (e z.val).2)) ∧
      ∀ {n m l : ℤ} (w : l = n+m) x y,
        pairing R.toExternal F (D X) (D Y) (D V) d w x y = R.prod f w x y := by
  obtain ⟨f,hf,ef⟩ := R.relative (fitsLayer F (D X) (D Y) (D V) d)
  refine ⟨f,?_,fun w x y => DFunLike.congr_fun (DFunLike.congr_fun (ef w) x) y⟩
  intro z
  by_cases a : (e z.val).1 ∈ sk X (p-1)
  · exact ((hf z).1 (.inl a)).trans (smashBase (.inl (coordBase _ _ a))).symm
  by_cases b : (e z.val).2 ∈ sk Y (q-1)
  · exact ((hf z).1 (.inr b)).trans (smashBase (.inr (coordBase _ _ b))).symm
  obtain ⟨i,j⟩ := (fitsLayer F (D X) (D Y) (D V) d).2 z.val z.property a b
  change (e z.val).1 ∈ sk X p at i
  change (e z.val).2 ∈ sk Y q at j
  unfold coord
  rw [dite_eq_left i,dite_eq_left j]
  exact (hf z).2 a b

abbrev rebracket (e : V.X ≃ₜ δ.W.X × X.X) : V.X ≃ₜ X.X × δ.W.X :=
  ((e.trans (δ.e.prodCongr (Homeomorph.refl _))).trans (Homeomorph.prodAssoc _ _ _)).trans
    ((Homeomorph.refl _).prodCongr δ.e.symm)

variable {e : V.X ≃ₜ δ.W.X × X.X} (F : Filtered δ.W X V e)

include F in
lemma rightFiltered : Filtered X δ.W V (rebracket δ e) := by
  intro z k
  rw [F]
  change _ ↔ ∃ i j, i+j ≤ k ∧ (δ.e (e z).1).1 ∈ sk X i ∧
    δ.e.symm ((δ.e (e z).1).2,(e z).2) ∈ sk δ.W j
  constructor
  · rintro ⟨a,b,h,h₁,h₂⟩
    obtain ⟨i,j,u,r,s⟩ := (δ.filt _ a).mp h₁
    refine ⟨i,j+b,by omega,r,(δ.filt _ _).mpr ?_⟩
    rw [δ.e.apply_symm_apply]
    exact ⟨j,b,le_rfl,s,h₂⟩
  · rintro ⟨a,b,h,h₁,h₂⟩
    rw [δ.filt,δ.e.apply_symm_apply] at h₂
    obtain ⟨i,j,u,r,s⟩ := h₂
    exact ⟨a+i,j,by omega,(δ.filt _ _).mpr ⟨a,i,le_rfl,h₁,r⟩,s⟩

include F in
lemma tripleProduct {p q s n m r : ℤ}
    (x : (coCouple (D X) T).C.E p n) (y : (coCouple (D X) T).C.E q m)
    (z : (coCouple (D X) T).C.E s r) :
    pairing R.toExternal F (D δ.W) (D X) (D V) rfl rfl
      (pairing R.toExternal δ.filt (D X) (D X) (D δ.W) rfl rfl x y) z =
    pairing R.toExternal (rightFiltered δ F) (D X) (D δ.W) (D V)
      (add_assoc p q s) (add_assoc n m r) x
      (pairing R.toExternal δ.filt (D X) (D X) (D δ.W) rfl rfl y z) := by
  obtain ⟨f,hf,ef⟩ := productTest R D δ.filt (p := p) (q := q) rfl
  obtain ⟨g,hg,eg⟩ := productTest R D δ.filt (p := q) (q := s) rfl
  obtain ⟨i,hi,ei⟩ := productTest R D F (p := p+q) (q := s) rfl
  obtain ⟨j,hj,ej⟩ := productTest R D (rightFiltered δ F) (add_assoc p q s)
  rw [ei,ej,ef,eg]
  refine R.assoc (A := L D X p) (B := L D X q) (C := L D X s)
    (D := L D δ.W (p+q)) (E := L D δ.W (q+s)) (F := L D V (p+q+s)) f g i j ?_ rfl x y z
  intro t
  left
  rcases casesPiece ((D V).L (p+q+s)) t with rfl|⟨w,rfl⟩
  · exact ⟨_,_,_,_,_,i.point_eq,j.point_eq,f.point_eq,g.point_eq⟩
  let a := (δ.e (e w.val).1).1
  let b := (δ.e (e w.val).1).2
  let c := (e w.val).2
  refine ⟨coord (D X) p a,coord (D X) q b,coord (D X) s c,
    coord (D δ.W) (p+q) (e w.val).1,coord (D δ.W) (q+s) (δ.e.symm (b,c)),
    hi w,hj w,?_,?_⟩
  · unfold coord
    split
    · exact hf _
    · rename_i h
      rw [f.point_eq]
      split
      · rename_i ha
        split
        · rename_i hb
          exact (h ((δ.filt _ _).mpr ⟨p,q,le_rfl,ha,hb⟩)).elim
        · exact (smashBase (.inr rfl)).symm
      · exact (smashBase (.inl rfl)).symm
  · by_cases h : δ.e.symm (b,c) ∈ sk δ.W (q+s)
    · have v := hg ⟨_,h⟩
      simp only [Homeomorph.apply_symm_apply] at v
      rw [coord,dite_eq_left h]
      exact v
    rw [coord,dite_eq_right h,g.point_eq]
    rw [δ.filt,Homeomorph.apply_symm_apply] at h
    unfold coord
    split
    · rename_i hb
      split
      · rename_i hc
        exact (h ⟨q,s,le_rfl,hb,hc⟩).elim
      · exact (smashBase (.inr rfl)).symm
    · exact (smashBase (.inl rfl)).symm

variable {U : FinCW.{u}} {u : V.X ≃ₜ Y.X × U.X} (J : Filtered Y U V u)
  (a : CellularMap X.X Y.X) (b : CellularMap X.X U.X)

def tensorMap (J : Filtered Y U V u) (a : CellularMap X.X Y.X) (b : CellularMap X.X U.X)
    (δ : Diagonal X) : CellularMap X.X V.X where
  map := (⟨u.symm,u.symm.continuous⟩ : C(Y.X × U.X,V.X)).comp
    ((a.map.prodMap b.map).comp (components δ))
  skeletal n := by
    intro x hx
    let k := (n : ℤ)-1
    have v (Y : FinCW) : sk Y k = skeletonLT Y.X n := by simp [sk,k]
    obtain ⟨i,j,h,hi,hj⟩ := skParts δ (x := x) (p := k) ((v X).ge hx)
    apply (v V).le
    change u.symm (a.map (components δ x).1,b.map (components δ x).2) ∈ sk V k
    rw [J,u.apply_symm_apply]
    exact ⟨i,j,h,a.skeletal _ hi,b.skeletal _ hj⟩

lemma naturalPair (α : Induced (D X) (D Y) a) (β : Induced (D X) (D U) b)
    (c : Induced (D X) (D V) (tensorMap J a b δ))
    {p q k n m l : ℤ} (d : k = p+q) (w : l = n+m)
    (x : (coCouple (D Y) T).C.E p n) (y : (coCouple (D U) T).C.E q m) :
    (coComparison c T).g k l (pairing R.toExternal J (D Y) (D U) (D V) d w x y) =
      internalPair R D δ d w ((coComparison α T).g p n x) ((coComparison β T).g q m y) := by
  obtain ⟨f,hf,ef⟩ := productTest R D δ.filt d
  obtain ⟨g,hg,eg⟩ := productTest R D J d
  change pull T l (L D X k) (L D V k) (c.l k) _ =
    pull T l (L D X k) (L D δ.W k) ((diagMap D δ).l k)
      (pairing R.toExternal δ.filt (D X) (D X) (D δ.W) d w
        ((coComparison α T).g p n x) ((coComparison β T).g q m y))
  erw [eg,ef,preProd,preProd]
  have h : ∀ z s t, f ((diagMap D δ).l k z) = smashPoint _ _ s t →
      g (c.l k z) = smashPoint _ _ (α.l p s) (β.l q t) := by
    intro z s t he
    rcases casesPiece ((D X).L k) z with rfl|⟨v,rfl⟩
    · rw [c.l k |>.point_eq,g.point_eq]
      rw [(diagMap D δ).l k |>.point_eq,f.point_eq] at he
      exact (smashBase (.inl (α.l p).point_eq)).symm.trans (smashCongr (α.l p) (β.l q) he)
    erw [(diagMap D δ).eqL,hf] at he
    refine Eq.trans ?_ (smashCongr (α.l p) (β.l q) he)
    erw [c.eqL,hg]
    have h0 : u ((tensorMap J a b δ).map v.val) =
        (a.map (components δ v.val).1,b.map (components δ v.val).2) := u.apply_symm_apply _
    simp only [h0]
    obtain ⟨i,j,hij,hi,hj⟩ := skParts δ v.property
    by_cases ha : i ≤ p-1
    · exact (smashBase (.inl (coordBase (D Y) p (a.skeletal _ (monoSk ha hi))))).trans
        (smashBase (.inl ((congrArg (α.l p) (coordBase (D X) p (monoSk ha hi))).trans
          (α.l p).point_eq))).symm
    by_cases hb : j ≤ q-1
    · exact (smashBase (.inr (coordBase (D U) q (b.skeletal _ (monoSk hb hj))))).trans
        (smashBase (.inr ((congrArg (β.l q) (coordBase (D X) q (monoSk hb hj))).trans
          (β.l q).point_eq))).symm
    have hx : (components δ v.val).1 ∈ sk X p := monoSk (by omega) hi
    have hy : (components δ v.val).2 ∈ sk X q := monoSk (by omega) hj
    change smashPoint _ _ (coord (D Y) p (a.map (components δ v.val).1))
      (coord (D U) q (b.map (components δ v.val).2)) =
      smashPoint _ _ (α.l p (coord (D X) p (components δ v.val).1))
        (β.l q (coord (D X) q (components δ v.val).2))
    unfold coord
    erw [dite_eq_left hx,dite_eq_left hy,α.eqL,β.eqL,dite_eq_left (a.skeletal _ hx),dite_eq_left (b.skeletal _ hy)]
  have eq := R.natural (D := L D X k) (D' := L D X k)
    (A := L D X p) (B := L D X q) (A' := L D Y p) (B' := L D U q)
    (f.comp ((diagMap D δ).l k)) (g.comp (c.l k)) (α.l p) (β.l q) (.id _) h w x y
  rw [T.identity] at eq
  exact eq

include F in
lemma tripleHom :
    (tensorMap F δ.f (CellularMap.id X.X) δ).map.Homotopic
      (tensorMap (rightFiltered δ F) (CellularMap.id X.X) δ.f δ).map := by
  let a : C(δ.W.X × X.X,V.X) := ⟨e.symm,e.symm.continuous⟩
  let b : C(X.X × δ.W.X,V.X) :=
    ⟨(rebracket δ e).symm,(rebracket δ e).symm.continuous⟩
  have h := ContinuousMap.Homotopic.refl (ContinuousMap.id X.X)
  have l := (ContinuousMap.Homotopic.refl a).comp ((δ.hom.prodMap h).comp (componentsHom δ))
  have r := (ContinuousMap.Homotopic.refl b).comp ((h.prodMap δ.hom).comp (componentsHom δ))
  refine l.trans (ContinuousMap.Homotopic.trans ?_ r.symm)
  apply (show ∀ {f g : C(X.X,V.X)}, f = g → f.Homotopic g from by rintro f _ rfl; exact .refl _)
  ext x
  change e.symm (δ.e.symm (x,x),x) =
    e.symm (δ.e.symm (x,(δ.e (δ.e.symm (x,x))).1),(δ.e (δ.e.symm (x,x))).2)
  rw [δ.e.apply_symm_apply]

def inducedId (G : Geometry X) : Induced G G (CellularMap.id X.X) :=
  ⟨fun _ => .id _,fun _ => .id _,fun _ => .id _,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

lemma identityLayer (G : Geometry X) {p n : ℤ} (x : (coCouple G T).C.E p n) :
    (coComparison (inducedId G) T).g p n x = x :=
  DFunLike.congr_fun (T.identity n (G.L p).obj) x

lemma associative : Associative (internalPair R D δ) := by
  intro t ht p q s n m r x y z hx hy hz
  obtain ⟨V,e,F⟩ := ProductCW.model δ.W X
  let J := rightFiltered δ F
  let id := CellularMap.id X.X
  obtain ⟨a⟩ := induced (D X) (D V) (tensorMap F δ.f id δ)
  obtain ⟨b⟩ := induced (D X) (D V) (tensorMap J id δ.f δ)
  have xy := (rule R.toExternal δ.filt (D X) (D X) (D δ.W)).cycles 1 rfl rfl
    (cycleEarlier ht hx) (cycleEarlier ht hy)
  have xyz := (rule R.toExternal F (D δ.W) (D X) (D V)).cycles 1 rfl rfl xy (cycleEarlier ht hz)
  have h := homotopicPull a b (tripleHom δ F) _ xyz
  have h₁ := naturalPair R D δ F δ.f id (diagMap D δ) (inducedId (D X)) a rfl rfl
    (pairing R.toExternal δ.filt (D X) (D X) (D δ.W) rfl rfl x y) z
  have h₂ := naturalPair R D δ J id δ.f (inducedId (D X)) (diagMap D δ) b
    (add_assoc p q s) (add_assoc n m r) x
    (pairing R.toExternal δ.filt (D X) (D X) (D δ.W) rfl rfl y z)
  rw [identityLayer] at h₁ h₂
  rw [h₁,tripleProduct R D δ F x y z,h₂] at h
  exact boundaryLater ht h
end Triple

open IncidenceIntegral (sphStage)
section Spheres
open Topology TopologicalSpace
open private fromK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private sphereT2 from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree
open private continuous_to_kification continuous_from_kification_id
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

lemma sphereCompact (p : ℕ) : CompactSpace (sphStage.{u} p) :=
  (diskPlusQuot p).surjective.compactSpace (diskPlus p).continuous

lemma pairContinuous (p q : ℕ) :
    Continuous (fun z : sphStage.{u} p × sphStage.{u} q => smashPoint _ _ z.1 z.2) := by
  let := sphereCompact.{u} p
  let := sphereCompact.{u} q
  let := sphereT2.{u} p
  let := sphereT2.{u} q
  let K := CompHaus.of (sphStage.{u} p × sphStage.{u} q)
  exact (smashQ _ _).continuous.comp
    (show Continuous (X := K) (Y := Spaces.product (sphStage p) (sphStage q)) id from
      @continuous_to_kification.{u} _ _ K (ContinuousMap.id K))

def smashLift {A B C : BasedSpace.{u}} (f : A → B → C)
    (h : Continuous (fun p : A × B => f p.1 p.2))
    (l : ∀ b, f A.point b = C.point) (r : ∀ a, f a B.point = C.point) :
    BasedMap (smash A B) C := by
  have base (p : A × B) (e : p.1 = A.point ∨ p.2 = B.point) : f p.1 p.2 = C.point := by
    rcases e with e|e
    · rw [e,l]
    · rw [e,r]
  refine ⟨⟨Quot.lift (fun z : A × B => f z.1 z.2)
      (fun p q e => (base p e.1).trans (base q e.2).symm),?_⟩,l _⟩
  exact (smashQ A B).continuous_iff.mpr (@fromK.{u} (A × B) C instTopologicalSpaceProd _ _ h)

def pairMaps {A B C E : BasedSpace.{u}} (a : BasedMap A C) (b : BasedMap B E)
    (h : Continuous (fun z : C × E => smashPoint C E z.1 z.2)) :
    BasedMap (smash A B) (smash C E) :=
  smashLift (fun x y => smashPoint _ _ (a x) (b y))
    (h.comp ((a.hom.continuous.comp continuous_fst).prodMk (b.hom.continuous.comp continuous_snd)))
    (fun _ => smashBase (.inl a.point_eq)) (fun _ => smashBase (.inr b.point_eq))

def timeLeft (p q : ℕ) (t : I) :
    BasedMap (smash (sphStage.{u} p) (sphStage q)) (smash (sphStage (p+1)) (sphStage q)) :=
  pairMaps ⟨⟨suspMk (sphStage p) t,(continuous_suspMk _).comp (continuous_const.prodMk continuous_id)⟩,
    suspMk_eq_point (.inr (.inr rfl))⟩ (.id _) (pairContinuous (p+1) q)

lemma timeContinuous (p q : ℕ) :
    Continuous (fun z : I × smash (sphStage.{u} p) (sphStage q) => timeLeft p q z.1 z.2) := by
  apply (smashQ _ _).continuous_lift_prod_right
  have h : Continuous (X := Spaces.product (sphStage.{u} p) (sphStage q))
      (Y := sphStage p × sphStage q) id := @continuous_from_kification_id.{u} _ instTopologicalSpaceProd
  exact (pairContinuous (p+1) q).comp
    (((continuous_suspMk (sphStage p)).comp
      (continuous_fst.prodMk (continuous_fst.comp (h.comp continuous_snd)))).prodMk
      (continuous_snd.comp (h.comp continuous_snd)))

def splitStep {p q : ℕ} (f : BasedMap (sphStage.{u} (q+p)) (smash (sphStage p) (sphStage q))) :
    BasedMap (sphStage (q+(p+1))) (smash (sphStage (p+1)) (sphStage q)) :=
  suspDesc (X := sphStage (q+p)) ⟨fun z => timeLeft p q z.1 (f z.2),
    (timeContinuous p q).comp (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd))⟩ (by
    rintro ⟨t,z⟩ h
    change timeLeft p q t (f z) = _
    rcases (or_assoc.mpr h) with h|h
    · obtain ⟨⟨a,b⟩,e⟩ := (smashQ _ _).surjective (f z)
      rw [← e]
      exact smashBase (.inl (suspMk_eq_point (or_assoc.mp (.inl h))))
    · change z = _ at h
      rw [h,f.point_eq,(timeLeft p q t).point_eq])

def cut : ∀ p q : ℕ, BasedMap (sphStage.{u} (q+p)) (smash (sphStage p) (sphStage q))
  | 0,q => ⟨⟨fun z => smashPoint (sphStage 0) (sphStage q) (ULift.up true) z,
      (pairContinuous 0 q).comp (continuous_const.prodMk continuous_id)⟩,smashBase (.inr rfl)⟩
  | p+1,q => splitStep (cut p q)

def joinZero (q : ℕ) :
    BasedMap (smash (sphStage.{u} 0) (sphStage q)) (sphStage q) := by
  letI : DiscreteTopology (sphStage.{u} 0) := inferInstanceAs (DiscreteTopology (ULift.{u} Bool))
  let f (a : sphStage.{u} 0) (y : sphStage.{u} q) := if (show ULift.{u} Bool from a).down then y else (sphStage q).point
  refine smashLift f ?_ (fun _ => rfl) ?_
  · exact continuous_prod_of_discrete_left.mpr fun x => by
      change Continuous (f x)
      unfold f
      split <;> first | exact continuous_id | exact continuous_const
  · rintro ⟨_|_⟩ <;> rfl

def joinStep {p q : ℕ}
    (f : BasedMap (smash (sphStage.{u} p) (sphStage q)) (sphStage (q+p))) :
    BasedMap (smash (sphStage (p+1)) (sphStage q)) (sphStage (q+(p+1))) := by
  let g (y : sphStage.{u} q) : BasedMap (sphStage p) (sphStage (q+p)) :=
    ⟨⟨fun x => f (smashPoint _ _ x y), f.hom.continuous.comp
      ((pairContinuous p q).comp (continuous_id.prodMk continuous_const))⟩,
      (congrArg f (smashBase (.inl rfl))).trans f.point_eq⟩
  refine smashLift (fun a b => suspMap (g b) a) ?_ (fun b => (suspMap (g b)).point_eq) ?_
  · let := sphereCompact.{u} q
    let := sphereT2.{u} q
    have h : IsQuotientMap (fun z : I × sphStage.{u} p => suspMk (sphStage p) z.1 z.2) :=
      isQuotientMap_quot_mk
    apply h.continuous_lift_prod_left
    exact (continuous_suspMk _).comp ((continuous_fst.comp continuous_fst).prodMk
      (f.hom.continuous.comp ((pairContinuous p q).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  · intro a
    obtain ⟨⟨t,x⟩,rfl⟩ := (show Function.Surjective
      (fun z : I × sphStage.{u} p => suspMk (sphStage p) z.1 z.2) from
        (isQuotientMap_quot_mk).surjective) a
    exact suspMk_eq_point (.inr (.inr ((congrArg f (smashBase (.inr rfl))).trans f.point_eq)))

def join : ∀ p q : ℕ, BasedMap (smash (sphStage.{u} p) (sphStage q)) (sphStage (q+p))
  | 0,q => joinZero q
  | p+1,q => joinStep (join p q)

lemma cutJoin (p q : ℕ) (a : sphStage.{u} p) (b : sphStage.{u} q) :
    cut p q (join p q (smashPoint _ _ a b)) = smashPoint _ _ a b := by
  induction p with
  | zero =>
    rcases a with ⟨_|_⟩
    · exact (cut 0 q).point_eq.trans (smashBase (.inl rfl)).symm
    · rfl
  | succ p ih =>
    obtain ⟨⟨t,x⟩,rfl⟩ := (show Function.Surjective
      (fun z : I × sphStage.{u} p => suspMk (sphStage p) z.1 z.2) from
        (isQuotientMap_quot_mk).surjective) a
    exact congrArg (timeLeft p q t) (ih x)

lemma joinCut (p q : ℕ) (z : sphStage.{u} (q+p)) : join p q (cut p q z) = z := by
  induction p with
  | zero => rfl
  | succ p ih =>
    obtain ⟨⟨t,x⟩,rfl⟩ := (show Function.Surjective
      (fun z : I × sphStage.{u} (q+p) => suspMk (sphStage (q+p)) z.1 z.2) from
        (isQuotientMap_quot_mk).surjective) z
    change join (p+1) q (timeLeft p q t (cut p q x)) = suspMk _ t x
    have ht := congrArg (suspMk (sphStage (q+p)) t) (ih x)
    obtain ⟨⟨a,b⟩,he⟩ := (smashQ _ _).surjective (cut p q x)
    rw [← he] at ht ⊢
    exact ht

def splitting : Splitting.{u} where
  cut := cut
  inverse := join
  left := joinCut
  right p q z := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (smashQ _ _).surjective z
    exact cutJoin p q a b
  zero _ _ := rfl
  succ p q z a b h t := congrArg (timeLeft p q t) h
end Spheres

section Sign
variable (S : Splitting.{u}) {t v : ℤ}

abbrev coeff (x : T.H t star) (y : T.H v star) : T.H (t+v) star :=
  R.prod (smashDiagonal star) rfl x y

lemma signedSucc {M : Type u} [AddCommGroup M] (x : M) (q : ℕ) (t : ℤ) :
    sign t (sign (t*q) x) = sign (t*(q+1 : ℤ)) x := by
  rw [mul_add,mul_one]
  unfold sign
  split_ifs <;> first | omega | rfl | exact neg_neg _

abbrev toPoint := backward (A := star.{u}) (X := sph 0) pointHomeo rfl

lemma shiftZero (T : Theory.{u}) (t : ℤ) (x : T.H t star) :
    coShift T t 0 t (by omega) x = pull T t (sph 0) star toPoint x := by
  rw [coShift]
  rfl

lemma productZero (x : T.H t star) (y : T.H v star) :
    R.prod (D := sph 0) (A := sph 0) (B := sph 0) (S.cut 0 0) rfl
      (coShift T t 0 t (by omega) x) (coShift T v 0 v (by omega) y) =
    coShift T (t+v) 0 (t+v) (by omega) (coeff R x y) := by
  rw [shiftZero,shiftZero,shiftZero]
  symm
  refine R.natural (D := sph 0) (D' := star) (A := sph 0) (B := sph 0)
    (A' := star) (B' := star) (S.cut 0 0) (smashDiagonal star)
    toPoint toPoint toPoint ?_ rfl x y
  intro z a b h
  rw [S.zero] at h
  refine Eq.trans ?_ (smashCongr toPoint toPoint h)
  rcases z with ⟨_|_⟩
  · exact (smashBase (.inl rfl)).trans (smashBase (.inr rfl)).symm
  · rfl

lemma rightShift (x : T.H t star) (y : T.H v star)
    (q : ℕ) (m l : ℤ) (h : m = q+v) (w : l = t+m) :
    R.prod (D := sph q) (A := sph 0) (B := sph q) (S.cut 0 q) w
      (coShift T t 0 t (by omega) x) (coShift T v q m h y) =
    coShift T (t+v) q l (by omega) (sign (t*q) (coeff R x y)) := by
  induction q generalizing m l with
  | zero =>
    obtain rfl : m = v := by omega
    subst l
    rw [show t * ((0 : ℕ) : ℤ) = 0 by simp]
    exact productZero R S x y
  | succ q ih =>
    obtain ⟨m',rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
    obtain rfl : l = t+m'+1 := by omega
    rw [csSucc T q m' v (by omega),csSucc T q (t+m') (t+v) (by omega)]
    have c := R.suspendRight (D := sph q) (A := sph 0) (B := sph q)
      (S.cut 0 q) (sphereObj (q+1)) (sphereObj (q+1)) (S.cut 0 (q+1))
    have e : ∀ z a b, S.cut 0 q z = smashPoint _ _ a b → ∀ s : I,
        S.cut 0 (q+1) (suspMk (sph q).val s z) =
          smashPoint _ _ a (suspMk (sph q).val s b) := by
      intro z a b he s
      rw [S.zero] at he ⊢
      let j : BasedMap (sphStage q) (sphStage (q+1)) :=
        ⟨⟨suspMk _ s,(continuous_suspMk _).comp (continuous_const.prodMk continuous_id)⟩,
          suspMk_eq_point (.inr (.inr rfl))⟩
      exact smashCongr (.id _) j he
    refine (c e (coShift T t 0 t (by omega) x) (coShift T v q m' (by omega) y)).trans ?_
    erw [ih m' (t+m') (by omega) rfl,Nat.cast_succ,← signedSucc]
    unfold sign
    split_ifs <;> simp

lemma shiftProduct (x : T.H t star) (y : T.H v star)
    (p q : ℕ) (n m l : ℤ) (h : n = p+t) (g : m = q+v) (w : l = n+m) :
    R.prod (D := sph (q+p)) (A := sph p) (B := sph q) (S.cut p q) w
      (coShift T t p n h x) (coShift T v q m g y) =
    coShift T (t+v) (q+p) l (by omega) (sign (t*q) (coeff R x y)) := by
  induction p generalizing n l with
  | zero =>
    obtain rfl : n = t := by omega
    exact rightShift R S x y q m l g w
  | succ p ih =>
    obtain ⟨n',rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
    obtain rfl : l = n'+m+1 := by omega
    erw [csSucc T p n' t (by omega),csSucc T (q+p) (n'+m) (t+v) (by omega)]
    refine (R.suspendLeft (D := sph (q+p)) (A := sph p) (B := sph q)
      (S.cut p q) (sphereObj (q+p+1)) (sphereObj (p+1)) (S.cut (p+1) q)
      (S.succ p q) (coShift T t p n' (by omega) x) (coShift T v q m g y)).trans ?_
    exact congrArg (T.shift (n'+m) (sph (q+p)) (sphereObj (q+p+1))) (ih n' (n'+m) (by omega) rfl)
end Sign

section Orientations
open IncidenceIntegral (Rmap)
open private signs signFormula from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IncidenceBoundary
open private Rcomp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IncidenceGenerators

lemma orientations : ∃ ε : ℕ → ℤˣ, Oriented.{u} ε ∧
    ∀ {X : FinCW.{u}} (G : Geometry X), BoundaryDegrees G ε := by
  obtain ⟨B⟩ := IncidenceIntegral.layerComparison.{u}
  obtain ⟨S⟩ := IncidenceIntegral.integralSuspension.{u}
  let w := fun n => ((B.gen n).trans (S.σ n (sph n))).trans (B.gen (n+1)).symm
  refine ⟨signs w,⟨B,S,sphereObj,rfl,fun _ => rfl⟩,?_⟩
  intro X G n i j
  rw [incidenceEntry (B := X)]
  let z := Chains.incidenceDegree X.X n i j
  let f := edgeEntry G i j
  suffices d : stableDegree (n+1) f = -(w n z) by
    rw [d]
    exact signFormula w n z
  have h : Rmap (n+1) f (B.gen (n+1) 1) = -S.σ n (sph n) (B.gen n z) := by
    let E : BasedMap (G.L (↑(n+1 : ℕ))).obj.val (suspension (G.L n).obj.val) := edge G n
    change Rmap (n+1) ((suspMap (cellOut G j)).comp (E.comp (cellIn G i))) (B.gen (n+1) 1) = _
    rw [← Rcomp,← Rcomp,← B.inclusion G (n+1) i (cellIn G i) (cellInDisk G i),
      IncidenceIntegral.boundaryFormula B S G n E (representsEdge G n),map_neg]
    erw [
      ← S.natural n (X := (G.L n).obj) (Y := sph n) (cellOut G j),
      B.projection G n (cellIn G) j (cellOut G j) (cellInDisk G) (projectSame G j) (projectOther G j)]
    rfl
  rw [IncidenceIntegral.sphereDegree (n+1) f (sphereAction (n+1)).choose] at h
  have v := congrArg (B.gen (n+1)).symm h
  rw [map_zsmul,AddEquiv.symm_apply_apply,zsmul_eq_mul,Int.cast_id,mul_one,map_neg] at v
  exact v

def cellMaps (G : Geometry X) : CellMaps G where
  ins := cellIn G
  out := cellOut G
  disk := cellInDisk G
  same := projectSame G
  other := projectOther G

variable (G : Geometry X) (ε : ℕ → ℤˣ) (T : Theory.{u})
def elementary {p : ℕ} {n t : ℤ} (h : n = p+t) (i : Cell X.X p) (x : T.H t star) :
    T.H n (G.L p).obj :=
  pull T n (G.L p).obj (sph p) (cellOut G i) (cs ε T p n t h x)

lemma elementaryValue {p : ℕ} {n t : ℤ} (h : n = p+t) (i : Cell X.X p)
    (x : T.H t star) (j : Cell X.X p) :
    value (X := X) (M := T.H t star) j
      (coColumn G ε T p n t h (elementary G ε T h i x)) =
        (Finsupp.single i (1 : ℤ) j) • x := by
  refine (coBasis G T (cs ε T p n t h) i x (basisCell X j)).trans ?_
  unfold basisCell
  rw [LinearEquiv.apply_symm_apply]
  by_cases e : i = j
  · subst j; rfl
  · rw [Finsupp.single_eq_of_ne e,Finsupp.single_eq_of_ne (Ne.symm e)]

open scoped Classical
lemma expansion {p : ℕ} {n t : ℤ} (h : n = p+t) (x : T.H n (G.L p).obj) :
    ∃ J : Finset (Cell X.X p), x = ∑ i ∈ J, elementary G ε T h i
      (value (X := X) (M := T.H t star) i (coColumn G ε T p n t h x)) := by
  let := X.fin
  let : Finite (Cell X.X p) := Finite.of_injective (fun i => (⟨p,i⟩ : Σ n, Cell X.X n))
    (fun _ _ e => by cases e; rfl)
  let := Fintype.ofFinite (Cell X.X p)
  refine ⟨Finset.univ,?_⟩
  apply (coColumn G ε T p n t h).injective
  rw [map_sum]
  apply coExt (B := X) (s := p)
  intro j
  let ev : (Chains.cellularCochains X.X (T.H t star)).X p →+ T.H t star :=
    { toFun := value (X := X) (M := T.H t star) j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (coColumn G ε T p n t h x) = ev (∑ i : Cell X.X p, coColumn G ε T p n t h
    (elementary G ε T h i (value (X := X) (M := T.H t star) i (coColumn G ε T p n t h x))))
  rw [map_sum,Finset.sum_eq_single j]
  · exact ((elementaryValue G ε T h j _ j).trans (by rw [Finsupp.single_eq_same,one_smul]; rfl)).symm
  · intro i _ hij
    exact (elementaryValue G ε T h i _ j).trans (by rw [Finsupp.single_eq_of_ne hij.symm,zero_smul])
  · simp
end Orientations

section Formula
variable (S : Splitting.{u}) (ε : ℕ → ℤˣ)

lemma sphereEvaluation {p q : ℕ} {n m t v : ℤ} (h : n = p+t) (g : m = q+v)
    (x : T.H t star) (y : T.H v star)
    (a : BasedMap (sphStage (q+p)) (sphStage (q+p))) :
    (cs ε T (q+p) (n+m) (t+v) (by omega)).symm
      (pull T (n+m) (sph (q+p)) (sph (q+p)) a
        (R.prod (D := sph (q+p)) (A := sph p) (B := sph q) (S.cut p q) rfl
          (cs ε T p n t h x) (cs ε T q m v g y))) =
    (ε (q+p) : ℤ) • (stableDegree (q+p) a • sign (t*q)
      (coeff R ((ε p : ℤ) • x) ((ε q : ℤ) • y))) := by
  have e₁ : cs ε T p n t h x = coShift T t p n h ((ε p : ℤ) • x) :=
    (map_zsmul (coShift T t p n h) (ε p : ℤ) x).symm
  have e₂ : cs ε T q m v g y = coShift T v q m g ((ε q : ℤ) • y) :=
    (map_zsmul (coShift T v q m g) (ε q : ℤ) y).symm
  rw [e₁,e₂,shiftProduct,pullDegree]
  let A := coShift T (t+v) (q+p) (n+m) (by omega)
  let z := sign (t*q) (coeff R ((ε p : ℤ) • x) ((ε q : ℤ) • y))
  change A.symm ((ε (q+p) : ℤ) • (stableDegree (q+p) a • A z)) = _
  rw [map_zsmul,map_zsmul,AddEquiv.symm_apply_apply]

lemma ordinary (hε : BoundaryDegrees (D X) ε) :
    Ordinary R (coPage (D X) ε T hε) (internalPair R D δ) δ (smashDiagonal star) ε S := by
  refine ⟨cellMaps (D X),@elementary _ (D X) ε T,?_,?_,?_⟩
  · exact fun h i x j => elementaryValue (D X) ε T h i x j
  · exact fun h x => expansion (D X) ε T h x
  intro p q i j a
  let k : ℤ := ↑(q+p : ℕ)
  have d : k = (p : ℤ)+q := by unfold k; omega
  obtain ⟨f,hf,ef⟩ := productTest R D δ.filt d
  let G := D X
  let u := (diagMap D δ).l k
  let P := pairMaps (cellOut G i) (cellOut G j) (pairContinuous p q)
  let F := (S.inverse p q).comp (P.comp (f.comp u))
  let A := F.comp (cellIn G a)
  refine ⟨stableDegree (q+p) A,⟨F,?_,?_⟩,?_⟩
  · intro z
    change S.inverse p q (P (f ((diagMap D δ).l k _))) = _
    erw [(diagMap D δ).eqL,hf]
    rfl
  · exact IncidenceIntegral.sphereDegree (q+p) A (sphereAction (q+p)).choose
  intro t v n m h g x y
  let x' := elementary G ε T h i x
  let y' := elementary G ε T g j y
  have net : ∀ z b c, f (u z) = smashPoint _ _ b c →
      S.cut p q (F z) = smashPoint _ _ (cellOut G i b) (cellOut G j c) := by
    intro z b c e
    change S.cut p q (S.inverse p q (P (f (u z)))) = _
    rw [S.right,e]
    rfl
  have r := R.natural (D := L D X k) (D' := sph (q+p))
    (A := L D X p) (B := L D X q) (A' := sph p) (B' := sph q)
    (f.comp u) (S.cut p q) (cellOut G i) (cellOut G j) F net rfl
    (cs ε T p n t h x) (cs ε T q m v g y)
  have eval : internalPair R D δ d rfl x' y' =
      pull T (n+m) (G.L k).obj (sph (q+p)) F
        (R.prod (D := sph (q+p)) (A := sph p) (B := sph q) (S.cut p q) rfl
          (cs ε T p n t h x) (cs ε T q m v g y)) := by
    change pull T (n+m) (L D X k) (L D δ.W k) u
      (pairing R.toExternal δ.filt G G (D δ.W) d rfl x' y') = _
    erw [ef,preProd]
    exact r.symm
  refine (coEval G T (cs ε T (q+p) (n+m) (t+v) (by omega))
    (internalPair R D δ d rfl x' y') a).trans ?_
  erw [eval,← pullComp]
  exact sphereEvaluation R S ε h g x y A
end Formula

theorem productsAHSS : multiplicative.{u} := by
  refine ⟨prove_convergence,?_⟩
  intro T hp R
  obtain ⟨ε,he,hε⟩ := orientations.{u}
  refine ⟨geometry,fun X => coPage (geometry X) ε T (hε _),ε,splitting,
    smashDiagonal star,he,fun _ => rfl,?_,?_⟩
  · intro X Y f
    obtain ⟨m⟩ := induced (geometry X) (geometry Y) f
    exact ⟨m,coNatural _ _ ε T m (hε _) (hε _)⟩
  intro X
  refine ⟨(prove_construction _).2.2,AHSS.coSecond _,AHSS.coLimit _ ε T (hε _),
    AHSS.coPairs _ ε T (hε _),diagonal X,internalPair R geometry,?_,
    fun δ γ => independent R geometry δ γ⟩
  intro δ
  exact ⟨internalFormula R geometry δ ε (fun _ => hε _),internalDescent R geometry δ,
    ordinary R geometry δ splitting ε (hε _),
    unital R geometry δ ε (hε _) (associative R geometry δ),
    limitProduct R geometry δ ε (hε _)⟩
end IndexGeometry.TOP05.Multiplicative

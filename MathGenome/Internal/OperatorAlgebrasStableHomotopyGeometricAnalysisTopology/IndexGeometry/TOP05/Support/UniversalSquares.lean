import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CupSquares
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsReducedKunneth
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Squares
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalSquares
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealProjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PowerLift

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.UniversalSquares
open PowerLiftSpec SmashSpec UniversalSquaresSpec
open SpaceBridge (smashPoint)
open RealProjectiveSpec (E RP projection stage)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000

open RealProjective (coordinate coord flip flip_flip flip_ne)
open P202Specs.RealProjectiveRing (standardSphereInclusion)

lemma hausdorff : T2Space E := by
  apply T2Space.of_injective_continuous (f := fun t i => coordinate i t) _
    (continuous_pi fun i => (coordinate i).continuous)
  intro x y
  induction x using Quot.inductionOn with
  | _ a =>
    induction y using Quot.inductionOn with
    | _ b =>
      intro eq
      let r := max a.1 b.1
      have ha : a.1 ≤ r := le_max_left _ _
      have hb : b.1 ≤ r := le_max_right _ _
      have e : standardSphereInclusion a.1 r ha a.2 = standardSphereInclusion b.1 r hb b.2 := by
        apply Subtype.ext
        ext i
        have h : coord i a.1 a.2 = coord i b.1 b.2 := congrFun eq i
        rw [RealProjective.coord_extend _ _ _ ha, RealProjective.coord_extend _ _ _ hb] at h
        simpa only [coord,dite_eq_left i.isLt] using h
      exact (Quot.sound (RealProjectiveSpec.Step.extend _ _ ha a.2)).trans
        ((congrArg (stage r) e).trans (Quot.sound (RealProjectiveSpec.Step.extend _ _ hb b.2)).symm)

lemma dichotomy (g : C₂) : g = 1 ∨ g = τ := by
  change g.toAdd = (0 : ZMod 2) ∨ g.toAdd = 1
  exact (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _

@[instance_reducible] def action {T : Type} (f : T → T) (hf : Function.Involutive f) : MulAction C₂ T where
  smul g x := if g = 1 then x else f x
  one_smul _ := rfl
  mul_smul g h x := by
    rcases dichotomy g with rfl|rfl <;> rcases dichotomy h with rfl|rfl
    · rfl
    · rfl
    · rfl
    · exact (hf x).symm

lemma actionContinuous {T : Type} [TopologicalSpace T] (f : T → T)
    (hf : Function.Involutive f) (hc : Continuous f) :
    letI := action f hf
    ContinuousConstSMul C₂ T := by
  let := action f hf
  constructor
  intro g
  rcases dichotomy g with rfl|rfl
  · exact continuous_id
  · exact hc

lemma regular {X : BasedSpace.{0}} (D : Double X) (h : Nonempty (Retraction X)) :
    Regular D.data := by
  apply PowerLift.permutationRegular D.data X h
  left
  refine ⟨Homeomorph.refl _,rfl,?_⟩
  intro g
  rcases dichotomy g with rfl|rfl
  · exact ⟨1,fun x => one_smul D.data.G _⟩
  · exact ⟨Equiv.swap 0 1,fun x => D.swap (x 0) (x 1)⟩

theorem models : UniversalSquaresSpec.models := by
  intro X
  obtain ⟨s,hs⟩ := PowerLift.rearrangement.1 X
  have hi : Function.Involutive s := by
    intro w
    obtain ⟨p,rfl⟩ := (SmashComparison.quot X X).surjective w
    exact (congrArg s (hs p.1 p.2)).trans (hs p.2 p.1)
  let := action flip flip_flip
  let := action s hi
  have hf : IsCancelSMul C₂ E := by
    constructor
    · intro g h x
      rcases dichotomy g with rfl|rfl <;> rcases dichotomy h with rfl|rfl
      · exact fun _ => rfl
      · exact fun e => (flip_ne x e).elim
      · exact fun e => (flip_ne x e.symm).elim
      · exact fun _ => rfl
  let D : Double X :=
    { haus := hausdorff, contract := RealProjective.contractible,
      ea := action flip flip_flip, ec := actionContinuous flip flip_flip flip.continuous,
      free := hf, wa := action s hi, wc := actionContinuous s hi s.hom.continuous,
      fixed := by intro g; rcases dichotomy g with rfl|rfl; exact rfl; exact s.point_eq
      sheets := RealProjective.fiber, swap := hs }
  exact ⟨D,regular D⟩

theorem diagonals : UniversalSquaresSpec.diagonals := by
  rintro X D Y ⟨C⟩ f
  obtain ⟨c,⟨hc,_⟩,_⟩ := cwComparison Y C
  let : UCompactlyGeneratedSpace.{0} Y :=
    (basedCW_isCGWH (BasedCW.mk Y C.val.hausdorff c hc)).1
  let d := fun y : Y => smashPoint X X (f y) (f y)
  let δ := fun p : Y × RP => π D.data (RealProjective.sectionPoint p.2,d p.1)
  have rule (y : Y) (t : E) : δ (y,projection t) = π D.data (t,d y) := by
    unfold δ
    dsimp only
    rcases (D.sheets t _).mp (RealProjective.section_eq (projection t)) with e|e
    · rw [e]
    · rw [e]
      apply (PowerLift.covering D.data).apply_eq_iff_mem_orbit.mpr
      exact ⟨τ,Prod.ext rfl (D.swap _ _)⟩
  have hd : Continuous d := PowerLift.contPoint X X f.hom.continuous f.hom.continuous
  have hq : Topology.IsQuotientMap (Prod.map (id : Y → Y) projection) :=
    (IsOpenMap.id.prodMap RealProjective.covering.isOpenMap).isQuotientMap
      (continuous_id.prodMap projection.hom.continuous)
      (Function.surjective_id.prodMap RealProjective.cov.1)
  have hδ : Continuous δ := by
    apply hq.continuous_iff.mpr
    exact ((proj D.data).map.hom.continuous.comp
      (continuous_snd.prodMk (hd.comp continuous_fst))).congr (fun p => (rule p.1 p.2).symm)
  refine ⟨TopCat.ofHom ⟨δ,hδ⟩,rule,?_⟩
  intro g hg
  apply TopCat.ext
  rintro ⟨y,b⟩
  obtain ⟨t,rfl⟩ := RealProjective.cov.1 b
  exact (hg y t).trans (rule y t).symm

section More
open PowerLift (comp)
open P202Specs.RelativeSingularChains (PairMap)

lemma fiber_independent (D : Data.{0}) (e t : D.E) (n : ℕ) (z : H (borel D) n) :
    pull (fiber D e) n z = pull (fiber D t) n z := by
  unfold PowerLiftSpec.fiber
  rw [← comp,← comp,← PowerLift.down_inc D t n (pull (proj D) n z),
    PowerLift.inc_down,PowerLift.inc_down]

lemma lift_of_fixed {X : BasedSpace.{0}} (D : Double X) (n : ℕ)
    (h : Bottom D.data (n+n)) (r : Nonempty (Retraction X)) (a : Class X n)
    (fixed : ∀ v, ProductClass X X n n a a v → Fixed D.data (n+n) v) :
    ∃! b, Lifts D n a b := by
  obtain ⟨v,hv,uv⟩ := PowerLift.uniqueProduct r r n n a a
  obtain ⟨e⟩ := (inferInstance : Nonempty D.data.E)
  obtain ⟨inj,res⟩ := PowerLift.restriction D.data _ h e
  obtain ⟨z,hz⟩ := (res v).mp (fixed v hv)
  refine ⟨z,fun t => ?_,fun w hw => inj ((uv _ (hw e)).trans hz.symm)⟩
  rwa [fiber_independent D.data t e,hz]

lemma based_of_lifts {X : BasedSpace.{0}} (D : Double X) (e : E) (n : ℕ)
    (a : Class X n) (r : Regular D.data) (h : ∃! b, Lifts D n a b) :
    ∃! z, BasedLift D e n a z := by
  let A := D.data
  let q := PowerLift.qp (KB A) ≫ PowerLift.unidentify A e
  have uq : Function.Bijective (pull (PowerLift.unidentify A e) (n+n)) :=
    Function.bijective_iff_has_inverse.mpr ⟨pull (PowerLift.identify A e) (n+n),
      PowerLift.retPull (f := PowerLift.identify A e) (g := PowerLift.unidentify A e)
        ⟨ContinuousMap.Homotopy.refl _,fun _ x => x.property⟩ _,
      PowerLift.retPull (f := PowerLift.unidentify A e) (g := PowerLift.identify A e)
        ⟨ContinuousMap.Homotopy.refl _,fun _ x => x.property⟩ _⟩
  have bq : Function.Bijective (pull q (n+n)) := by
    have eq : ⇑(pull q (n+n)) = pull (PowerLift.qp (KB A)) (n+n) ∘
        pull (PowerLift.unidentify A e) (n+n) := funext fun z => (comp _ _ _ z).symm
    rw [eq]
    exact (PowerLift.sectionComparison A r (n+n)).2.1.comp uq
  obtain ⟨b,hb,ub⟩ := h
  obtain ⟨z,hz⟩ := bq.2 (pull (forgetB A) (n+n) b)
  refine ⟨z,⟨b,q,hb,rfl,hz⟩,?_⟩
  rintro w ⟨c,p,hc,hp,hw⟩
  have ep : p = q := PairMap.ext _ _ hp
  exact bq.1 (by rw [← ep, hw, ub c hc,ep]; exact hz.symm)

theorem based_of_universal (h : UniversalSquaresSpec.lifts) : UniversalSquaresSpec.based := by
  intro n hn D e a
  obtain ⟨_,r,b⟩ := h n hn D a
  exact based_of_lifts D e n a r b

lemma four_natural (n : ℕ) (a : Class (K n) n) (D B : Data.{0})
    (h : sq (sq (K n)) ≃ₜ D.W) (j : sq (sq (K n)) ≃ₜ B.W)
    (φ : D.G →* B.G) (l : C(D.E,B.E)) (f : BasedMap D.W B.W)
    (hl : ∀ g t, l (g • t) = φ g • l t) (hf : ∀ g x, f (g • x) = φ g • f x)
    (he : ∀ x, f (h x) = j x) (hd : h (sq (sq (K n))).point = D.W.point) :
    ∃ F : borel D ⟶ borel B,
      (∀ t x, F.map (π D (t,x)) = π B (l t,f x)) ∧
      ∀ z, FourLift B n j a z → FourLift D n h a (pull F _ z) := by
  obtain ⟨F,hF,hn⟩ := PowerLift.natural D B φ l f hl hf
  refine ⟨F,hF,?_⟩
  rintro z ⟨g,c,hg,hc,hz⟩
  let p : BasedMap (sq (sq (K n))) D.W := ⟨⟨h,h.continuous⟩,hd⟩
  refine ⟨p,c,fun _ => rfl,hc,?_⟩
  intro e
  have eq : pointed p ≫ pointed f = pointed g :=
    PairMap.ext _ _ (TopCat.ext fun x => (he x).trans (hg x).symm)
  rw [hn,comp,eq]
  exact hz (l e)

end More
section Resolution
open JointGeometry.HigherDiagonals.Specs (Operation Coherent)
open JointGeometry.Squares.Specs (cupI normalizedCoboundary squareCochain)
open JointGeometry.Squares
open P202Specs.CupProduct (Cochain delta cup pullback oneCochain)
open private restrictNormalized extendNormalized restrict_delta extend_delta from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Squares
open private operation_above from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_HigherDiagonals

variable (D : ∀ i, Operation.{0} i) (hD : Coherent D) {X Y : TopCat.{0}} {n : ℕ}

def coeff (a b : Cochain k X n) (j : ℕ) : Cochain k X (n+j) :=
  if hj : j ≤ n then singularCupI D (i := n-j) (by omega) a b else 0

lemma coeff_self (a : Cochain k X n) (j : ℕ) :
    coeff D a a j = squareCochain D X n j a := rfl

include hD in
lemma coeff_pull (f : Y ⟶ X) (a b : Cochain k X n) (j : ℕ) :
    pullback k f _ (coeff D a b j) = coeff D (pullback k f n a) (pullback k f n b) j := by
  unfold coeff
  split
  · exact singularCupI_natural D hD f _ _ _
  · exact map_zero _

include hD in
lemma coeff_delta (a b : Cochain k X n) (ha : delta k X n a = 0) (hb : delta k X n b = 0)
    (j : ℕ) : delta k X _ (coeff D a b j) = coeff D a b (j+1) + coeff D b a (j+1) := by
  have ra : normalizedCoboundary _ _ (restrictNormalized a) = 0 := by
    rw [← restrict_delta,ha]; rfl
  have rb : normalizedCoboundary _ _ (restrictNormalized b) = 0 := by
    rw [← restrict_delta,hb]; rfl
  by_cases hj : j < n
  · simp only [coeff,dite_eq_left hj.le,dite_eq_left (show j+1 ≤ n from hj),singularCupI]
    rw [extend_delta]
    have e : n-j = n-(j+1)+1 := by omega
    have aux {i : ℕ} (hi : i = n-(j+1)+1) (p : n+n = n+j+i) :
        normalizedCoboundary _ _ (cupI D p (restrictNormalized a) (restrictNormalized b)) =
        cupI D (m := n+(j+1)) (i := n-(j+1)) (by omega) (restrictNormalized a) (restrictNormalized b) +
        cupI D (m := n+(j+1)) (i := n-(j+1)) (by omega) (restrictNormalized b) (restrictNormalized a) := by
      subst i
      rw [cupI_coboundary_succ D hD,ra,rb]
      simp
    rw [aux e]
    rfl
  · by_cases he : j = n
    · subst j
      simp only [coeff,le_refl,↓reduceDIte,Nat.sub_self,singularCupI,Nat.not_succ_le_self]
      rw [extend_delta,cupI_coboundary_zero D hD,ra,rb]
      simp [extendNormalized]
    · simp [coeff,show ¬ j ≤ n by omega,show ¬ j+1 ≤ n by omega]

include hD in
lemma coeff_symm (hn : 0 < n) (a b : Cochain k X n) (ha : delta k X n a = 0) (hb : delta k X n b = 0) :
    coeff D a b 0 + coeff D b a 0 = 0 := by
  cases n with
  | zero =>
    omega
  | succ m =>
    have ra : normalizedCoboundary _ _ (restrictNormalized a) = 0 := by
      rw [← restrict_delta,ha]; rfl
    have rb : normalizedCoboundary _ _ (restrictNormalized b) = 0 := by
      rw [← restrict_delta,hb]; rfl
    have eq := cupI_coboundary_succ D hD (m := m) (i := m+1) (by omega)
      (restrictNormalized a) (restrictNormalized b)
    rw [ra,rb] at eq
    have z : cupI D (m := m) (i := m+1+1) (by omega)
        (restrictNormalized a) (restrictNormalized b) = 0 := by
      unfold cupI
      rw [operation_above _ _ (hD.1 _) _ _ (by omega)]
      simp
    rw [z,map_zero] at eq
    simp only [cupI_zero_left,cupI_zero_right,zero_add] at eq
    simp only [coeff,Nat.zero_le,↓reduceDIte,Nat.sub_zero,singularCupI]
    exact congrArg (fun c => extendNormalized (X := X) (n := m+1) c) eq.symm

lemma sign_trivial {p : ℕ} (x : Cochain k X p) (m : ℕ) : (-1 : ℤ)^m • x = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_smul,ih,neg_smul,one_smul]
    exact (neg_eq_iff_add_eq_zero).mpr (ZModModule.add_self _)

def corrected {p : ℕ} (s : Cochain k X 0) (a b : Cochain k X p) :=
  a + cup k X p 0 (a+b) s

lemma correction_delta {p : ℕ} (s : Cochain k X 0) (a b : Cochain k X p)
    (h : delta k X p a = delta k X p b) :
    delta k X p (corrected s a b) =
      delta k X p a + cup k X p 1 (a+b) (delta k X 0 s) := by
  unfold corrected
  erw [map_add,P202.CupProduct.cup_leibniz k X p 0 (a+b) s,map_add,h,ZModModule.add_self,map_zero,
    LinearMap.zero_apply,sign_trivial]
  exact congrArg _ (zero_add _)

lemma correction_swap {p : ℕ} (s : Cochain k X 0) (a b : Cochain k X p) :
    corrected (oneCochain k X + s) b a = corrected s a b := by
  have unit : cup k X p 0 (a+b) (oneCochain k X) = a+b :=
    (P202.CupProduct.cup_unit k X p (a+b)).2
  unfold corrected
  rw [add_comm b a,map_add,unit,← add_assoc,add_left_comm b a b,ZModModule.add_self,add_zero]

/-- Express the power in Horner form. The last vertex sheet corrects
each coefficient before descent, and its coboundary is the parameter. -/
def tower (s : Cochain k X 0) (a b : Cochain k X n) :
    ∀ j : ℕ, Cochain k X (n+j)
  | 0 => corrected s (coeff D a b 0) (coeff D b a 0)
  | j+1 => corrected s (coeff D a b (j+1)) (coeff D b a (j+1)) +
      cup k X (n+j) 1 (tower s a b j) (delta k X 0 s)

include hD in
lemma tower_delta (hn : 0 < n) (s : Cochain k X 0) (a b : Cochain k X n)
    (ha : delta k X n a = 0) (hb : delta k X n b = 0) (j : ℕ) :
    delta k X _ (tower D s a b j) = coeff D a b (j+1) + coeff D b a (j+1) := by
  have eq (l : ℕ) : delta k X _ (coeff D a b l) = delta k X _ (coeff D b a l) := by
    rw [coeff_delta D hD _ _ ha hb,coeff_delta D hD _ _ hb ha]; exact add_comm _ _
  induction j with
  | zero =>
    rw [tower,correction_delta _ _ _ (eq 0),coeff_symm D hD hn _ _ ha hb,map_zero,
      LinearMap.zero_apply,add_zero (delta k X _ _),coeff_delta D hD _ _ ha hb]
  | succ j ih =>
    erw [tower,map_add,correction_delta _ _ _ (eq _),coeff_delta D hD _ _ ha hb,
      P202.CupProduct.cup_leibniz k X (n+j) 1 _ _,ih]
    have d : delta k X 1 (delta k X 0 s) = 0 := by
      exact LinearMap.congr_fun (P202.CupProduct.delta_squared k X 0) s
    rw [d,map_zero,sign_trivial]
    have cancel {p : ℕ} (x y : Cochain k X p) : x + y + (y + 0) = x := by
      rw [add_zero,add_assoc,ZModModule.add_self,add_zero]
    exact cancel _ _

include hD in
lemma tower_closed (hn : 0 < n) (s : Cochain k X 0) (a b : Cochain k X n)
    (ha : delta k X n a = 0) (hb : delta k X n b = 0) :
    delta k X _ (tower D s a b n) = 0 := by
  rw [tower_delta D hD hn _ _ _ ha hb]
  simp [coeff]

lemma pull_delta (f : Y ⟶ X) (s : Cochain k X 0) :
    pullback k f 1 (delta k X 0 s) = delta k Y 0 (pullback k f 0 s) := by
  apply LinearMap.ext
  intro x
  exact congrArg s (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((P202Specs.SingularChains.chainMap k k f).comm 1 0)) x)

lemma correction_pull (f : Y ⟶ X) (s : Cochain k X 0) (a b : Cochain k X n) :
    pullback k f n (corrected s a b) =
      corrected (pullback k f 0 s) (pullback k f n a) (pullback k f n b) := by
  unfold corrected
  erw [map_add,P202.CupProduct.cup_natural k f n 0,map_add]

include hD in
lemma tower_pull (f : Y ⟶ X) (s : Cochain k X 0) (a b : Cochain k X n) (j : ℕ) :
    pullback k f _ (tower D s a b j) =
      tower D (pullback k f 0 s) (pullback k f n a) (pullback k f n b) j := by
  induction j with
  | zero => rw [tower,correction_pull,coeff_pull D hD,coeff_pull D hD,tower]
  | succ j ih =>
    rw [tower.eq_2,tower.eq_2,map_add,correction_pull,coeff_pull D hD,coeff_pull D hD]
    refine congrArg₂ (· + ·) rfl ?_
    exact (P202.CupProduct.cup_natural k f (n+j) 1 (tower D s a b j) (delta k X 0 s)).trans
      (congrArg₂ (fun x y => cup k Y (n+j) 1 x y) ih (pull_delta f s))

lemma tower_swap (s : Cochain k X 0) (a b : Cochain k X n) (j : ℕ) :
    tower D (oneCochain k X + s) b a j = tower D s a b j := by
  induction j with
  | zero => rw [tower,correction_swap,tower]
  | succ j ih =>
    rw [tower,correction_swap,ih,map_add,P202.CupProduct.oneCochain_cocycle,zero_add,tower.eq_2]

def horner (u : Cochain k X 1) (a : Cochain k X n) : ∀ j, Cochain k X (n+j)
  | 0 => squareCochain D X n 0 a
  | j+1 => squareCochain D X n (j+1) a + cup k X (n+j) 1 (horner u a j) u

lemma tower_diag (s : Cochain k X 0) (a : Cochain k X n) (j : ℕ) :
    tower D s a a j = horner D (delta k X 0 s) a j := by
  have h (p : ℕ) (c : Cochain k X p) : corrected s c c = c := by
    rw [corrected,ZModModule.add_self,map_zero,LinearMap.zero_apply,add_zero]
  induction j with
  | zero => rw [tower,h,coeff_self,horner]
  | succ j ih => rw [tower,h,coeff_self,ih,horner.eq_2]

open RealProjective (Total sheet χ)
open P202Specs.SingularChains (Simplex face)
open Top03.SingularSimplexLifts (vertex)

def sheetCochain : Cochain k RealProjective.Total 0 :=
  Finsupp.llift k k k _ (fun t => sheet (vertex t 0))

lemma sheet_single (t : Simplex RealProjective.Total 0) :
    sheetCochain (Finsupp.single t 1) = sheet (vertex t 0) := by
  simp [sheetCochain]

lemma sheet_boundary : delta k RealProjective.Total 0 sheetCochain = pullback k projection 1 χ := by
  apply (Finsupp.basisSingleOne : Module.Basis _ k
    (P202Specs.SingularChains.Chains k RealProjective.Total 1)).ext
  intro t
  change sheetCochain (P202Specs.SingularChains.boundary k k RealProjective.Total 0
    (Finsupp.single t 1)) =
      χ (((P202Specs.SingularChains.chainMap k k projection).f 1).hom (Finsupp.single t 1))
  rw [P202.SingularChains.boundary_single,Fin.sum_univ_two,P202.SingularChains.chainMap_single]
  simp only [map_add,map_zsmul,sheet_single,RealProjective.vertex_face]
  change (-1 : ℤ)^0 • sheet (vertex t 1) + (-1 : ℤ)^1 • sheet (vertex t 0) =
    χ (Finsupp.single (RealProjective.push projection t) 1)
  rw [RealProjective.χ_single,RealProjective.change_push]
  simp [sub_eq_add_neg]

lemma sheet_swap : pullback k (TopCat.ofHom (X := RealProjective.Total)
    (Y := RealProjective.Total) flip) 0 sheetCochain =
    oneCochain k RealProjective.Total + sheetCochain := by
  apply (Finsupp.basisSingleOne : Module.Basis _ k
    (P202Specs.SingularChains.Chains k RealProjective.Total 0)).ext
  intro t
  let f : RealProjective.Total ⟶ RealProjective.Total := TopCat.ofHom flip
  change sheetCochain (((P202Specs.SingularChains.chainMap k k f).f 0).hom
    (Finsupp.single t 1)) = _ + _
  rw [P202.SingularChains.chainMap_single]
  change sheetCochain (Finsupp.single (RealProjective.push f t) 1) =
    oneCochain k RealProjective.Total (Finsupp.single t 1) + sheetCochain (Finsupp.single t 1)
  rw [sheet_single,sheet_single,RealProjective.vertex_push]
  change sheet (flip (vertex t 0)) = _ + _
  rw [RealProjective.sheet_flip]
  simp [oneCochain,P202.SingularChains.augmentationLinear_single,sub_eq_add_neg,
    show ∀ a : k, -a = a by decide]


include hD in
lemma tower_invariant (f : X ⟶ X) (s : Cochain k X 0) (a b : Cochain k X n)
    (hs : pullback k f 0 s = oneCochain k X + s)
    (ha : pullback k f n a = b) (hb : pullback k f n b = a) :
    pullback k f (n+n) (tower D s a b n) = tower D s a b n := by
  rw [tower_pull D hD,hs,ha,hb,tower_swap]

include hD in
lemma diagonal_formula (f : Y ⟶ X) (p : Y ⟶ RealProjective.Total)
    (s : Cochain k X 0) (a b : Cochain k X n)
    (hs : pullback k f 0 s = pullback k p 0 sheetCochain)
    (hab : pullback k f n a = pullback k f n b) :
    pullback k f (n+n) (tower D s a b n) =
      horner D (pullback k p 1 (pullback k projection 1 χ)) (pullback k f n a) n := by
  rw [tower_pull D hD,hs,← hab,tower_diag,← pull_delta,sheet_boundary]


open P202Specs.SingularChains (simplexEquiv chainMap)
open RealProjective (push)

lemma pull_single (f : X ⟶ Y) (c : Cochain k Y n) (t : Simplex X n) :
    pullback k f n c (Finsupp.single t 1) = c (Finsupp.single (push f t) 1) := by
  change c (((chainMap k k f).f n).hom (Finsupp.single t 1)) = _
  rw [P202.SingularChains.chainMap_single]

lemma simplex_surj (A : Data.{0}) (n : ℕ) :
    Function.Surjective (push (n := n) (proj A).map) := by
  intro t
  obtain ⟨s,hs⟩ := PowerLift.liftSimplex A (simplexEquiv _ n t)
  refine ⟨(simplexEquiv _ n).symm s,(simplexEquiv _ n).injective ?_⟩
  unfold push
  rw [P202.SingularChains.simplexEquiv_postcomp,Equiv.apply_symm_apply]
  exact ContinuousMap.ext (congrFun hs)

lemma orbit_pull_injective (A : Data.{0}) (n : ℕ) :
    Function.Injective (pullback k (proj A).map n) := by
  intro a b h
  apply (Finsupp.basisSingleOne : Module.Basis _ k
    (P202Specs.SingularChains.Chains k (borel A).space n)).ext
  intro t
  obtain ⟨s,rfl⟩ := simplex_surj A n t
  simp only [Finsupp.coe_basisSingleOne,← pull_single,h]

lemma simplex_deck (A : Data.{0}) {s t : Simplex (up A).space n}
    (e : push (proj A).map s = push (proj A).map t) :
    ∃ g : A.G, push (PowerLift.deck A g).map t = s := by
  let a : PowerLift.Δ n := Convexity.StdSimplex.single 0
  let u := simplexEquiv _ n s
  let v := simplexEquiv _ n t
  have eq : π A ∘ u = π A ∘ v := by
    have he := congrArg (simplexEquiv _ n) e
    unfold push at he
    rw [P202.SingularChains.simplexEquiv_postcomp,P202.SingularChains.simplexEquiv_postcomp] at he
    exact congrArg DFunLike.coe he
  obtain ⟨g,hg⟩ := (PowerLift.covering A).apply_eq_iff_mem_orbit.mp (congrFun eq a)
  refine ⟨g,(simplexEquiv _ n).injective ?_⟩
  unfold push
  rw [P202.SingularChains.simplexEquiv_postcomp]
  apply DFunLike.coe_injective
  apply (PowerLift.covering A).isCoveringMap.eq_of_comp_eq
    ((PowerLift.deck A g).map.hom.comp v).continuous u.continuous _ a
  · exact hg
  · exact funext fun x => ((PowerLift.covering A).apply_eq_iff_mem_orbit.mpr
      (show g • v x ∈ MulAction.orbit A.G (v x) from ⟨g,rfl⟩)).trans (congrFun eq x).symm

lemma descend_cochain (A : Data.{0}) (c : Cochain k (up A).space n)
    (inv : ∀ g, pullback k (PowerLift.deck A g).map n c = c) :
    ∃ b, pullback k (proj A).map n b = c := by
  choose lift hl using simplex_surj A n
  let b : Cochain k (borel A).space n :=
    Finsupp.llift k k k _ (fun t => c (Finsupp.single (lift t) 1))
  have pb : pullback k (proj A).map n b = c := by
    apply (Finsupp.basisSingleOne : Module.Basis _ k
      (P202Specs.SingularChains.Chains k (up A).space n)).ext
    intro s
    obtain ⟨g,hg⟩ := simplex_deck A (hl (push (proj A).map s))
    simp only [Finsupp.coe_basisSingleOne,pull_single]
    have ev (t) : b (Finsupp.single t 1) = c (Finsupp.single (lift t) 1) := by simp [b]
    rw [ev,← hg,← pull_single,inv]
  exact ⟨b,pb⟩

/-- Descent here is for actual cocycles. Pullback on cohomology along
the covering need not be injective in the degrees of the expansion. -/
lemma descend_cocycle (A : Data.{0}) (c : Cochain k (up A).space n)
    (hc : delta k _ n c = 0)
    (inv : ∀ g, pullback k (PowerLift.deck A g).map n c = c) :
    ∃! b : Cochain k (borel A).space n, delta k _ n b = 0 ∧
      pullback k (proj A).map n b = c := by
  obtain ⟨b,pb⟩ := descend_cochain A c inv
  refine ⟨b,⟨?_,pb⟩,fun w hw => orbit_pull_injective A n (hw.2.trans pb.symm)⟩
  apply orbit_pull_injective A (n+1)
  rw [map_zero,← hc,← pb]
  apply LinearMap.ext
  intro x
  exact congrArg b (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((chainMap k k (proj A).map).comm (n+1) n)) x)


lemma pull_comp {Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Cochain k Z n) :
    pullback k f n (pullback k g n a) = pullback k (f ≫ g) n a := by
  apply (Finsupp.basisSingleOne : Module.Basis _ k (P202Specs.SingularChains.Chains k X n)).ext
  intro t
  simp only [Finsupp.coe_basisSingleOne,pull_single]
  rfl

lemma pull_closed (f : X ⟶ Y) (a : Cochain k Y n) (ha : delta k Y n a = 0) :
    delta k X n (pullback k f n a) = 0 := by
  have e : pullback k f (n+1) (delta k Y n a) = delta k X n (pullback k f n a) := by
    apply LinearMap.ext
    intro x
    exact congrArg a (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((chainMap k k f).comm (n+1) n)) x)
  rw [← e,ha,map_zero]

variable {V : BasedSpace.{0}} (B : Double V)

def cartesian : Data.{0} :=
  let r : Spaces.product V V → Spaces.product V V := Prod.swap
  have hi : Function.Involutive r := fun _ => rfl
  have hc : Continuous r := by
    have c := (forgetK V V).map.hom.continuous
    exact SmashComparison.toK (X := V) (Y := V) (T := SmashComparison.kp V V)
      (f := r) ((continuous_snd.comp c).prodMk (continuous_fst.comp c))
  { G := C₂, E := E, haus := B.haus, contract := B.contract, ea := B.ea,
    ec := B.ec, free := B.free, W := Spaces.product V V, wa := action r hi,
    wc := actionContinuous r hi hc, fixed := by
      intro g
      rcases dichotomy g with rfl|rfl <;> rfl }

abbrev param : (up (cartesian B)).space ⟶ RealProjective.Total :=
  TopCat.ofHom ⟨Prod.fst,continuous_fst⟩

abbrev first : (up (cartesian B)).space ⟶ V.space :=
  TopCat.ofHom ⟨fun z => z.2.1,continuous_fst.comp
    ((forgetK V V).map.hom.continuous.comp continuous_snd)⟩

abbrev second : (up (cartesian B)).space ⟶ V.space :=
  TopCat.ofHom ⟨fun z => z.2.2,continuous_snd.comp
    ((forgetK V V).map.hom.continuous.comp continuous_snd)⟩

lemma sheet_action : (PowerLift.deck (cartesian B) τ).map ≫ param B =
    param B ≫ TopCat.ofHom (X := RealProjective.Total) (Y := RealProjective.Total) flip := by
  apply TopCat.ext
  intro z
  rcases (B.sheets z.1 _).mp (RealProjective.proj_flip z.1) with h|h
  · exact (flip_ne _ h.symm).elim
  · exact h.symm

def upstairs (a : Cochain k V.space n) :=
  tower D (pullback k (param B) 0 sheetCochain)
    (pullback k (first B) n a) (pullback k (second B) n a) n

include hD in
lemma cartesian_power (hn : 0 < n) (a : Cochain k V.space n) (ha : delta k _ n a = 0) :
    ∃! b : Cochain k (borel (cartesian B)).space (n+n), delta k _ _ b = 0 ∧
      pullback k (proj (cartesian B)).map _ b = upstairs D B a := by
  apply descend_cocycle
  · exact tower_closed D hD hn _ _ _ (pull_closed _ a ha) (pull_closed _ a ha)
  intro g
  rcases dichotomy g with rfl|rfl
  · apply (Finsupp.basisSingleOne : Module.Basis _ k
      (P202Specs.SingularChains.Chains k (up (cartesian B)).space (n+n))).ext
    intro t
    rw [Finsupp.coe_basisSingleOne,pull_single]
    have h : (PowerLift.deck (cartesian B) 1).map = 𝟙 _ :=
      TopCat.ext fun x => one_smul (cartesian B).G x
    rw [h]; rfl
  · apply tower_invariant D hD
    · rw [pull_comp,sheet_action,← pull_comp,sheet_swap,map_add,
        P202.CupProduct.oneCochain_pullback]
    · rw [pull_comp]; rfl
    · rw [pull_comp]; rfl


abbrev forgetProduct : (up (cartesian B)).space ⟶ (up B.data).space :=
  TopCat.ofHom ⟨fun z => (z.1,smashPoint V V z.2.1 z.2.2),
    continuous_fst.prodMk ((collapse V V).map.hom.continuous.comp continuous_snd)⟩

open P202Specs.AlexanderWhitney (productSpace)
abbrev toBase (T : TopCat.{0}) : productSpace T RealProjective.Total ⟶ productSpace T RP :=
  TopCat.ofHom ⟨Prod.map id projection,continuous_id.prodMap projection.hom.continuous⟩

lemma toBase_injective (T : TopCat.{0}) (m : ℕ) :
    Function.Injective (pullback k (toBase T) m) := by
  intro a b he
  apply (Finsupp.basisSingleOne : Module.Basis _ k
    (P202Specs.SingularChains.Chains k (productSpace T RP) m)).ext
  intro s
  let u := simplexEquiv _ m s
  let v : Simplex RP m := (simplexEquiv RP m).symm ⟨_,continuous_snd.comp u.continuous⟩
  obtain ⟨w,hw⟩ := RealProjective.lifts v
  let t : Simplex (productSpace T RealProjective.Total) m :=
    (simplexEquiv _ m).symm ⟨fun x => ((u x).1,simplexEquiv _ m w x),
      (continuous_fst.comp u.continuous).prodMk (simplexEquiv _ m w).continuous⟩
  have ht : push (toBase T) t = s := by
    apply (simplexEquiv _ m).injective
    unfold push
    rw [P202.SingularChains.simplexEquiv_postcomp]
    unfold t
    rw [Equiv.apply_symm_apply]
    have hw' := congrArg (simplexEquiv RP m) hw
    unfold push v at hw'
    rw [P202.SingularChains.simplexEquiv_postcomp,Equiv.apply_symm_apply] at hw'
    exact ContinuousMap.ext fun x => Prod.ext rfl (DFunLike.congr_fun hw' x)
  simp only [Finsupp.coe_basisSingleOne,← ht,← pull_single,he]

include hD in
lemma horner_pull (f : Y ⟶ X) (u : Cochain k X 1) (a : Cochain k X n) (j : ℕ) :
    pullback k f _ (horner D u a j) =
      horner D (pullback k f 1 u) (pullback k f n a) j := by
  induction j with
  | zero => rw [horner,squareCochain_natural D hD,horner]
  | succ j ih =>
    rw [horner.eq_2,horner.eq_2,map_add,squareCochain_natural D hD]
    refine congrArg₂ (· + ·) rfl ?_
    exact (P202.CupProduct.cup_natural k f (n+j) 1 (horner D u a j) u).trans
      (congrArg (fun x => cup k Y (n+j) 1 x (pullback k f 1 u)) ih)

abbrev fstMap (T Z : TopCat.{0}) : productSpace T Z ⟶ T := TopCat.ofHom ⟨Prod.fst,continuous_fst⟩
abbrev sndMap (T Z : TopCat.{0}) : productSpace T Z ⟶ Z := TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

include hD in
lemma diagonal_descent {W : BasedSpace.{0}} [UCompactlyGeneratedSpace.{0} W]
    (f : BasedMap W V) (a : Cochain k V.space n)
    (δ : productSpace W.space RP ⟶ (borel (cartesian B)).space)
    (hd : ∀ y t, δ (y,projection t) = π (cartesian B) (t,(f y,f y)))
    (b : Cochain k (borel (cartesian B)).space (n+n))
    (hb : pullback k (proj (cartesian B)).map _ b = upstairs D B a) :
    pullback k δ (n+n) b =
      horner D (pullback k (sndMap W.space RP) 1 χ)
        (pullback k (fstMap W.space RP ≫ TopCat.ofHom f.hom) n a) n := by
  let d : W.space ⟶ (Spaces.product V V).space :=
    TopCat.ofHom (X := W.space) (Y := (Spaces.product V V).space) ⟨fun y => (f y,f y),SmashComparison.toK (X := V) (Y := V)
      (f := fun y : W => (f y,f y)) (f.hom.continuous.prodMk f.hom.continuous)⟩
  let g : productSpace W.space RealProjective.Total ⟶ (up (cartesian B)).space :=
    TopCat.ofHom ⟨fun z => (z.2,d z.1),continuous_snd.prodMk (d.hom.continuous.comp continuous_fst)⟩
  have eq : toBase W.space ≫ δ = g ≫ (proj (cartesian B)).map :=
    TopCat.ext fun z => hd z.1 z.2
  apply toBase_injective
  rw [pull_comp,eq,← pull_comp,hb,horner_pull D hD]
  unfold upstairs
  rw [tower_pull D hD,pull_comp,pull_comp,pull_comp,pull_comp,pull_comp]
  have e : g ≫ first B = g ≫ second B := rfl
  rw [← e,tower_diag,← pull_delta,sheet_boundary,pull_comp]
  rfl


lemma cartesian_diagonal {W : BasedSpace.{0}} [UCompactlyGeneratedSpace.{0} W]
    (f : BasedMap W V) :
    ∃ δ : productSpace W.space RP ⟶ (borel (cartesian B)).space,
      ∀ y t, δ (y,projection t) = π (cartesian B) (t,(f y,f y)) := by
  let d : W.space ⟶ (Spaces.product V V).space :=
    TopCat.ofHom (X := W.space) (Y := (Spaces.product V V).space)
      ⟨fun y => (f y,f y),SmashComparison.toK (X := V) (Y := V)
        (f := fun y : W => (f y,f y)) (f.hom.continuous.prodMk f.hom.continuous)⟩
  let δ := fun p : W × RP => π (cartesian B) (RealProjective.sectionPoint p.2,d p.1)
  have rule (y : W) (t : E) : δ (y,projection t) = π (cartesian B) (t,d y) := by
    unfold δ
    dsimp only
    rcases (B.sheets t _).mp (RealProjective.section_eq (projection t)) with e|e
    · rw [e]
    · rw [e]
      apply (PowerLift.covering (cartesian B)).apply_eq_iff_mem_orbit.mpr
      exact ⟨τ,rfl⟩
  have hq : Topology.IsQuotientMap (Prod.map (id : W → W) projection) :=
    (IsOpenMap.id.prodMap RealProjective.covering.isOpenMap).isQuotientMap
      (continuous_id.prodMap projection.hom.continuous)
      (Function.surjective_id.prodMap RealProjective.cov.1)
  have hδ : Continuous δ := by
    apply hq.continuous_iff.mpr
    exact ((proj (cartesian B)).map.hom.continuous.comp
      (continuous_snd.prodMk (d.hom.continuous.comp continuous_fst))).congr
        (fun p => (rule p.1 p.2).symm)
  exact ⟨TopCat.ofHom ⟨δ,hδ⟩,rule⟩

lemma collapse_borel :
    ∃ q : borel (cartesian B) ⟶ borel B.data,
      (proj (cartesian B)).map ≫ q.map = forgetProduct B ≫ (proj B.data).map ∧
      ∀ {W : BasedSpace.{0}} (f : BasedMap W V)
        (δ : productSpace W.space RP ⟶ (borel (cartesian B)).space),
        (∀ y t, δ (y,projection t) = π (cartesian B) (t,(f y,f y))) →
        Diagonal B f (δ ≫ q.map) := by
  let p : BasedMap (cartesian B).W B.data.W :=
    ⟨(collapse V V).map.hom,rfl⟩
  let φ : (cartesian B).G →* B.data.G := MonoidHom.id C₂
  have hp : ∀ (g : (cartesian B).G) x, p (g • x) = (φ g) • p x := by
    intro g x
    rcases dichotomy g with rfl|rfl
    · exact (congrArg p (one_smul (cartesian B).G x)).trans (one_smul B.data.G (p x)).symm
    · exact (B.swap x.1 x.2).symm
  obtain ⟨q,hq,_⟩ := PowerLift.natural (cartesian B) B.data (MonoidHom.id C₂)
    (ContinuousMap.id E) p (fun _ _ => rfl) hp
  refine ⟨q,TopCat.ext fun z => hq z.1 z.2,?_⟩
  intro W f δ hd y t
  change q.map (δ (y,projection t)) = _
  rw [hd]
  exact hq t (f y,f y)

include hD in
theorem cartesian_comparison (hn : 0 < n) (a : Cochain k V.space n) (ha : delta k _ n a = 0) :
    ∃ b : Cochain k (borel (cartesian B)).space (n+n), delta k _ _ b = 0 ∧
      pullback k (proj (cartesian B)).map _ b = upstairs D B a ∧
      ∀ {W : BasedSpace.{0}} [UCompactlyGeneratedSpace.{0} W] (f : BasedMap W V),
      ∃ δ : productSpace W.space RP ⟶ (borel (cartesian B)).space,
        (∀ y t, δ (y,projection t) = π (cartesian B) (t,(f y,f y))) ∧
        pullback k δ (n+n) b =
          horner D (pullback k (sndMap W.space RP) 1 χ)
            (pullback k (fstMap W.space RP ≫ TopCat.ofHom f.hom) n a) n := by
  obtain ⟨b,⟨hc,hb⟩,_⟩ := cartesian_power D hD B hn a ha
  refine ⟨b,hc,hb,?_⟩
  intro W _ f
  obtain ⟨δ,hd⟩ := cartesian_diagonal B f
  exact ⟨δ,hd,diagonal_descent D hD B f a δ hd b hb⟩

end Resolution
section BottomDegree
open scoped TensorProduct
open P202Specs.RelativeSingularChains (Pair relativeHomology)
open P202Specs.AlexanderWhitney (Diagonal)
open Top03Specs.RelativeHomologyKunneth (TensorSum TensorSummand)
abbrev Hom (X : BasedSpace.{0}) (i : ℕ) := relativeHomology k k (pt X) i

/-- The degree in question has at most one nonzero class over the two-element field. -/
def SmallGroup (V : Type) [Zero V] : Prop := ∀ x y : V, x ≠ 0 → y ≠ 0 → x = y

namespace SmallGroup
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

lemma of_inj (h : SmallGroup W) (f : V → W) (hf : Function.Injective f) (hz : f 0 = 0) :
    SmallGroup V := by
  intro x y hx hy
  exact hf (h _ _ (fun e => hx (hf (e.trans hz.symm))) (fun e => hy (hf (e.trans hz.symm))))

lemma of_surj (h : SmallGroup V) (f : V → W) (hf : Function.Surjective f) (hz : f 0 = 0) :
    SmallGroup W := by
  intro x y hx hy
  obtain ⟨u,rfl⟩ := hf x
  obtain ⟨v,rfl⟩ := hf y
  exact congrArg f (h u v (by rintro rfl; contradiction) (by rintro rfl; contradiction))

variable [Module k V] [Module k W]

lemma dual (h : SmallGroup V) : SmallGroup (Module.Dual k V) := by
  intro f g hf hg
  have nz (φ : Module.Dual k V) (hφ : φ ≠ 0) (x : V) (hx : x ≠ 0) : φ x ≠ 0 := by
    intro e
    apply hφ
    ext y
    by_cases hy : y = 0
    · rw [hy,map_zero,map_zero]
    · rw [h y x hy hx,e]; rfl
  apply LinearMap.ext
  intro x
  by_cases hx : x = 0
  · rw [hx,map_zero,map_zero]
  · exact (by unfold SmallGroup; decide : SmallGroup k) _ _ (nz f hf x hx) (nz g hg x hx)

lemma of_dual (h : SmallGroup (Module.Dual k V)) : SmallGroup V :=
  h.dual.of_inj (Module.Dual.eval k V) (Module.eval_apply_injective k) (map_zero _)

lemma tensor (h : SmallGroup V) (l : SmallGroup W) : SmallGroup (V ⊗[k] W) := by
  have pure (z : V ⊗[k] W) (hz : z ≠ 0) : ∃ x : V, ∃ y : W, x ≠ 0 ∧ y ≠ 0 ∧ z = x ⊗ₜ[k] y := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      exact ⟨x,y,by rintro rfl; simp at hz,by rintro rfl; simp at hz,rfl⟩
    | add a b ha hb =>
      by_cases e : a = 0
      · rw [e,zero_add] at hz ⊢
        exact hb hz
      by_cases f : b = 0
      · rw [f,add_zero] at hz ⊢
        exact ha hz
      obtain ⟨x,y,hx,hy,rfl⟩ := ha e
      obtain ⟨u,v,hu,hv,rfl⟩ := hb f
      rw [h u x hu hx,l v y hv hy,ZModModule.add_self] at hz
      contradiction
  intro a b ha hb
  obtain ⟨x,y,hx,hy,rfl⟩ := pure a ha
  obtain ⟨u,v,hu,hv,rfl⟩ := pure b hb
  rw [h u x hu hx,l v y hv hy]
end SmallGroup

structure FirstDegree (X : BasedSpace.{0}) (p : ℕ) : Prop where
  low : ∀ i < p, Subsingleton (Hom X i)
  small : SmallGroup (Hom X p)

variable {X Y : BasedSpace.{0}} {p q : ℕ}

lemma tensor_low (h : FirstDegree X p) (l : FirstDegree Y q) (i j : ℕ)
    (e : i < p ∨ j < q) (z : Hom X i ⊗[k] Hom Y j) : z = 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [ha,hb,zero_add]
  | tmul x y =>
    rcases e with a|a
    · rw [(h.low i a).elim x 0,TensorProduct.zero_tmul]
    · rw [(l.low j a).elim y 0,TensorProduct.tmul_zero]

lemma tensor_sum_low (h : FirstDegree X p) (l : FirstDegree Y q) (n : ℕ) (hn : n < p+q) :
    Subsingleton (TensorSum k (pt X) (pt Y) n) := by
  have z (x : TensorSum k (pt X) (pt Y) n) : x = 0 := by
    induction x using DirectSum.induction_on with
    | zero => rfl
    | add a b ha hb => rw [ha,hb,zero_add]
    | of i x =>
      have e := i.property
      rw [tensor_low h l i.val.1 i.val.2 (by omega) x,map_zero]
  exact ⟨fun x y => (z x).trans (z y).symm⟩

lemma tensor_sum_small (h : FirstDegree X p) (l : FirstDegree Y q) :
    SmallGroup (TensorSum k (pt X) (pt Y) (p+q)) := by
  let f := DirectSum.lof k (Diagonal (p+q))
    (fun i => TensorSummand k (pt X) (pt Y) i.val) ⟨(p,q),rfl⟩
  apply (h.small.tensor l.small).of_surj f _ (map_zero f)
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0,map_zero f⟩
  | add a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y,map_add f _ _⟩
  | of i x =>
    by_cases e : i = ⟨(p,q),rfl⟩
    · subst i; exact ⟨x,rfl⟩
    have ne : i.val.1 < p ∨ i.val.2 < q := by
      by_contra he
      have := i.property
      exact e (Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)))
    rw [tensor_low h l _ _ ne x,map_zero]
    exact ⟨0,map_zero f⟩

abbrev evalEquiv (X : BasedSpace.{0}) (n : ℕ) : Class X n ≃ₗ[k] Module.Dual k (Hom X n) :=
  LinearEquiv.ofBijective _ (P202.UniversalCoefficients.evaluation_bijective k
    (P202Specs.RelativeSingularChains.ordinary k k (pt X)) n)

lemma FirstDegree.small_coh (h : FirstDegree X p) : SmallGroup (Class X p) :=
  h.small.dual.of_inj (evalEquiv X p) (evalEquiv X p).injective (map_zero _)

open private Top03.Products.homologyEquiv from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeCohomologyKunneth
open ProductsReducedKunneth (hb opair sum_bij)
open SmashComparison (Ret isoPair pm ph ofIso smashIso)
open Top03Specs.RelativeHomologyKunneth (tensorSumMap hMap)

lemma smash_equiv (rx : Nonempty (Retraction X)) (ry : Nonempty (Retraction Y)) (n : ℕ) :
    Nonempty (TensorSum k (pt X) (pt Y) n ≃ₗ[k] Hom (smash X Y) n) := by
  obtain ⟨x⟩ := rx
  obtain ⟨y⟩ := ry
  let R : Ret X := ⟨x.r,x.fix⟩
  let S : Ret Y := ⟨y.r,y.fix⟩
  obtain ⟨t⟩ := ProductsCoefficients.extended_exists.{0,0} k
  let e := t.toComparison
  have dx := hb k e (down X) (isoPair _ R.lift R.big R.small k)
  have dy := hb k e (down Y) (isoPair _ S.lift S.big S.small k)
  have dt : Function.Bijective (tensorSumMap k (down X) (down Y) n) :=
    sum_bij k _ fun i => TensorProduct.map_bijective (dx _) (dy _)
  obtain ⟨_,_,⟨s⟩,_⟩ := Top03.Products.relativeHomologyKunneth.{0,0} k
  have dz := hb k e (downProd X Y)
    (isoPair _ (pm R.lift S.lift) (ph R.big S.big) (ph R.small S.small) k) n
  have := SmashComparison.forgetIso X Y
  have dk := hb k e (forgetK X Y) (ofIso _ k) n
  have dc := hb k e (collapse X Y) (smashIso R S k) n
  exact ⟨(LinearEquiv.ofBijective _ dt).symm.trans
    ((Top03.Products.homologyEquiv k s (opair X) (opair Y) n).trans
    ((LinearEquiv.ofBijective _ dz).trans ((LinearEquiv.ofBijective _ dk).symm.trans
      (LinearEquiv.ofBijective _ dc))))⟩

lemma FirstDegree.smash_product (h : FirstDegree X p) (l : FirstDegree Y q)
    (rx : Nonempty (Retraction X)) (ry : Nonempty (Retraction Y)) :
    FirstDegree (smash X Y) (p+q) := by
  constructor
  · intro n hn
    obtain ⟨e⟩ := smash_equiv rx ry n
    let := tensor_sum_low h l n hn
    exact e.surjective.subsingleton
  · obtain ⟨e⟩ := smash_equiv rx ry (p+q)
    exact (tensor_sum_small h l).of_surj e e.surjective (map_zero _)

lemma low_iff (X : BasedSpace.{0}) (i : ℕ) :
    Subsingleton (Hom X i) ↔ Subsingleton (Class X i) := by
  rw [← Module.subsingleton_dual_iff (K := k)]
  exact (evalEquiv X i).toEquiv.subsingleton_congr.symm

open P202Specs.RelativeSingularChains (PairMap)

lemma pull_inverse {P Q : Pair.{0}} (f : P ⟶ Q) (g : Q ⟶ P) (h : f ≫ g = 𝟙 P)
    (n : ℕ) (a : H P n) : pull f n (pull g n a) = a := by
  rw [PowerLift.comp,h]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((P202.CohomologyPairs.functoriality k k).2.2.1 P n)) a

lemma pull_bij {P Q : Pair.{0}} (f : P ⟶ Q) (g : Q ⟶ P) (h : f ≫ g = 𝟙 P)
    (j : g ≫ f = 𝟙 Q) (n : ℕ) : Function.Bijective (pull f n) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨pull g n,pull_inverse g f j n,pull_inverse f g h n⟩

lemma FirstDegree.transport (h : FirstDegree X p) (f : BasedMap X Y)
    (hf : ∀ i, Function.Bijective (pull (pointed f) i)) : FirstDegree Y p := by
  constructor
  · intro i hi
    have := (low_iff X i).mp (h.low i hi)
    exact (low_iff Y i).mpr (hf i).1.subsingleton
  · apply SmallGroup.of_dual
    have hc := h.small_coh.of_inj _ (hf p).1 (map_zero _)
    exact hc.of_surj _ (evalEquiv Y p).surjective (map_zero _)

lemma action_fixed (D : Data.{0}) (h : FirstDegree D.W p) (a : Class D.W p) :
    Fixed D p a := by
  intro g
  by_cases ha : a = 0
  · rw [ha,map_zero]
  have inv : act D g⁻¹ ≫ act D g = 𝟙 _ :=
    PairMap.ext _ _ (TopCat.ext (fun x => smul_inv_smul g x))
  apply h.small_coh _ _ _ ha
  intro he
  apply ha
  rw [← pull_inverse _ _ inv p a,he,map_zero]

lemma retract_smash (r : Nonempty (Retraction X)) (s : Nonempty (Retraction Y)) :
    Nonempty (Retraction (smash X Y)) := by
  obtain ⟨x⟩ := r
  obtain ⟨y⟩ := s
  obtain ⟨z,_⟩ := PowerLift.smashRetraction.2 X Y x y
  exact ⟨z⟩

lemma unique_lift (D : Double X) (hp : 0 < p)
    (h : FirstDegree X p) (r : Nonempty (Retraction X)) (a : Class X p) :
    Bottom D.data (p+p) ∧ Regular D.data ∧ ∃! b, Lifts D p a b := by
  have s := h.smash_product h r r
  have b : Bottom D.data (p+p) := ⟨by omega,s.low⟩
  exact ⟨b,regular D r,lift_of_fixed D p b r a (fun v _ => action_fixed D.data s v)⟩

lemma four_lift {n : ℕ} (hn : 0 < n) (hk : FirstDegree (K n) n)
    (r : Nonempty (Retraction (K n))) (a : Class (K n) n) (D : Data.{0})
    (h : sq (sq (K n)) ≃ₜ D.W) (hd : FourAction D n h) :
    Bottom D ((n+n)+(n+n)) ∧ ∃! z, FourLift D n h a z := by
  let f : BasedMap (sq (sq (K n))) D.W := ⟨⟨h,h.continuous⟩,hd.1⟩
  let g : BasedMap D.W (sq (sq (K n))) := ⟨⟨h.symm,h.symm.continuous⟩,
    h.symm_apply_eq.mpr hd.1.symm⟩
  have bij := pull_bij (pointed f) (pointed g)
    (PairMap.ext _ _ (TopCat.ext fun x => h.symm_apply_apply x))
    (PairMap.ext _ _ (TopCat.ext fun x => h.apply_symm_apply x))
  have s := hk.smash_product hk r r
  have t := retract_smash r r
  have d := (s.smash_product s t t).transport f bij
  let m := (n+n)+(n+n)
  have bot : Bottom D m := ⟨by unfold m; omega,d.low⟩
  obtain ⟨c,hc,uc⟩ := PowerLift.uniqueProduct r r n n a a
  obtain ⟨v,hv,uv⟩ := PowerLift.uniqueProduct t t (n+n) (n+n) c c
  obtain ⟨w,hw⟩ := (bij m).2 v
  obtain ⟨e⟩ := (inferInstance : Nonempty D.E)
  obtain ⟨inj,extn⟩ := PowerLift.restriction D m bot e
  obtain ⟨z,hz⟩ := (extn w).mp (action_fixed D d w)
  refine ⟨bot,z,⟨f,c,fun _ => rfl,hc,fun u => ?_⟩,?_⟩
  · rw [fiber_independent D u e,hz,hw]
    exact hv
  · rintro y ⟨j,b,hj,hb,hy⟩
    have ej : j = f := BasedMap.ext hj
    subst j
    have eb := uc b hb
    subst b
    apply inj
    apply (bij m).1
    exact (uv _ (hy e)).trans (by rw [hz,hw])

open Top03Specs.RelativeExternalProducts (kronecker)
open Top03.Products.Expected (fstPairMap sndPairMap)
open Top03Specs.CohomologyCrossProduct (product)
open Top03Specs.HomologyCrossProduct (homologyCrossProduct)
open ProductsReducedKunneth (cb)
open PowerLift (comp)

lemma has_pairing {P : Pair.{0}} {i : ℕ} (a : H P i) (ha : a ≠ 0) :
    ∃ x, kronecker k P i a x ≠ 0 := by
  by_contra! h
  apply ha
  apply (P202.UniversalCoefficients.evaluation_bijective k
    (P202Specs.RelativeSingularChains.ordinary k k P) i).1
  rw [map_zero]
  exact LinearMap.ext h

lemma exterior_eq (a : Class X p) (b : Class Y q) :
    exterior (pt X) (pt Y) p q a b =
    Top03Specs.CohomologyCrossProduct.product k (thick X) (thick Y) (SmashComparison.thick_open X) (SmashComparison.thick_open Y)
      p q (pull (down X) p a ⊗ₜ[k] pull (down Y) q b) := by
  unfold Top03Specs.CohomologyCrossProduct.product
  rw [LinearMap.comp_apply,TensorProduct.map_tmul]
  have l := comp (fstPairMap (thick X) (thick Y)) (down X) p a
  have r := comp (sndPairMap (thick X) (thick Y)) (down Y) q b
  unfold exterior
  exact congrArg (fun z => (P202.RelativeCupProduct.cupProductOfComparison k
    P202.RelativeCupProduct.comparison).product _ (wedgeOpen (pt X) (pt Y)) p q z)
      (congrArg₂ (fun x y => x ⊗ₜ[k] y) l.symm r.symm)

lemma product_ne (rx : Nonempty (Retraction X)) (ry : Nonempty (Retraction Y))
    {a : Class X p} {b : Class Y q} {v} (hv : ProductClass X Y p q a b v) :
    v ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro h
    have ne : exterior (pt X) (pt Y) p q a b ≠ 0 := by
      intro he
      apply h
      exact (PowerLift.uniqueProduct rx ry p q a b).unique hv
        ⟨0,by rw [map_zero,map_zero],by rw [map_zero,he]⟩
    rw [exterior_eq] at ne
    constructor <;> intro e <;> rw [e,map_zero] at ne <;> simp at ne
  · rintro ⟨ha,hb⟩ rfl
    obtain ⟨x⟩ := rx
    obtain ⟨y⟩ := ry
    let R : Ret X := ⟨x.r,x.fix⟩
    let S : Ret Y := ⟨y.r,y.fix⟩
    obtain ⟨t⟩ := ProductsCoefficients.extended_exists.{0,0} k
    let e := t.toComparison
    have dx := cb k e (down X) (isoPair _ R.lift R.big R.small k) p
    have dy := cb k e (down Y) (isoPair _ S.lift S.big S.small k) q
    obtain ⟨u,hu⟩ := has_pairing (pull (down X) p a) (fun h => ha (dx.1 (h.trans (map_zero _).symm)))
    obtain ⟨w,hw⟩ := has_pairing (pull (down Y) q b) (fun h => hb (dy.1 (h.trans (map_zero _).symm)))
    obtain ⟨z,hz,hc⟩ := hv
    have := SmashComparison.forgetIso X Y
    have he : z = 0 := (cb k e (forgetK X Y) (ofIso _ k) _).1 (by rw [← hz,map_zero,map_zero])
    rw [he,map_zero,exterior_eq] at hc
    have eq := Top03.Products.relativeExternalProducts.pairing.matching k (thick X) (thick Y)
      (SmashComparison.thick_open X) (SmashComparison.thick_open Y) p q
      (pull (down X) p a) (pull (down Y) q b) u w
    rw [← hc,map_zero,LinearMap.zero_apply] at eq
    exact mul_ne_zero hu hw eq.symm

open PowerLift (smashLift wedgeEq contPoint probeSecond cgProbe)
open SmashComparison (quot kp)

/-- Inverse order of the four smash slots, with the two row types allowed
to be different. -/
lemma unshuffle (X Y : BasedSpace.{0}) :
    ∃ g : BasedMap (smash (sq X) (sq Y)) (sq (smash X Y)),
      ∀ x a y b, g (smashPoint _ _ (smashPoint X X x a) (smashPoint Y Y y b)) =
        smashPoint _ _ (smashPoint X Y x y) (smashPoint X Y a b) := by
  let Z := sq (smash X Y)
  let entry (x a : X) (y b : Y) :=
    smashPoint (smash X Y) (smash X Y) (smashPoint X Y x y) (smashPoint X Y a b)
  have left (x a : X) (e : x = X.point ∨ a = X.point) (y b : Y) :
      entry x a y b = Z.point := by
    apply wedgeEq
    exact e.imp (fun h => wedgeEq _ _ _ _ (.inl h)) (fun h => wedgeEq _ _ _ _ (.inl h))
  have right (x a : X) (y b : Y) (e : y = Y.point ∨ b = Y.point) :
      entry x a y b = Z.point := by
    apply wedgeEq
    exact e.imp (fun h => wedgeEq _ _ _ _ (.inr h)) (fun h => wedgeEq _ _ _ _ (.inr h))
  let row x a := smashLift Y Y (entry x a) Z.point (right x a)
  have flat (x a : X) (e : x = X.point ∨ a = X.point) : row x a = fun _ => Z.point := by
    funext z
    obtain ⟨v,rfl⟩ := (quot Y Y).surjective z
    exact left x a e v.1 v.2
  let pair := smashLift X X row (fun _ => Z.point) flat
  have axes (u : sq X) (v : sq Y) (e : u = (sq X).point ∨ v = (sq Y).point) :
      pair u v = Z.point := by
    rcases e with rfl|rfl
    · exact congrFun (flat X.point X.point (.inl rfl)) v
    · obtain ⟨w,rfl⟩ := (quot X X).surjective u
      exact right _ _ Y.point Y.point (.inl rfl)
  let g := smashLift (sq X) (sq Y) pair Z.point axes
  have cg : Continuous g := by
    apply (quot _ _).continuous_iff.mpr
    have r := (forgetK (sq X) (sq Y)).map.hom.continuous
    refine probeSecond Y Y (fun t : kp (sq X) (sq Y) => pair t.1) ?_ ⟨_,continuous_snd.comp r⟩
    intro A i j
    let : UCompactlyGeneratedSpace.{0} A := cgProbe A
    refine probeSecond X X (fun t : A => fun z => pair z (SmashComparison.q Y Y (j t)))
      ?_ ⟨_,continuous_fst.comp (r.comp i.continuous)⟩
    intro C l m
    let : UCompactlyGeneratedSpace.{0} C := cgProbe C
    have h := (forgetK X X).map.hom.continuous.comp m.continuous
    have k' := (forgetK Y Y).map.hom.continuous.comp (j.continuous.comp l.continuous)
    exact contPoint (smash X Y) (smash X Y)
      (contPoint X Y (continuous_fst.comp h) (continuous_fst.comp k'))
      (contPoint X Y (continuous_snd.comp h) (continuous_snd.comp k'))
  exact ⟨⟨⟨g,cg⟩,axes (sq X).point (sq Y).point (.inl rfl)⟩,fun _ _ _ _ => rfl⟩

def Reorders (f : BasedMap (sq (smash X Y)) (smash (sq X) (sq Y))) : Prop :=
  ∀ x y a b, f (smashPoint _ _ (smashPoint X Y x y) (smashPoint X Y a b)) =
    smashPoint _ _ (smashPoint X X x a) (smashPoint Y Y y b)

lemma reorder_injective {f : BasedMap (sq (smash X Y)) (smash (sq X) (sq Y))}
    (hf : Reorders f) (m : ℕ) : Function.Injective (pull (pointed f) m) := by
  obtain ⟨g,hg⟩ := unshuffle X Y
  have h : pointed g ≫ pointed f = 𝟙 _ := by
    apply PairMap.ext
    apply TopCat.ext
    intro z
    obtain ⟨⟨u,v⟩,rfl⟩ := (quot (sq X) (sq Y)).surjective z
    obtain ⟨x,rfl⟩ := (quot X X).surjective u
    obtain ⟨y,rfl⟩ := (quot Y Y).surjective v
    exact (congrArg f (hg x.1 x.2 y.1 y.2)).trans (hf x.1 y.1 x.2 y.2)
  exact Function.LeftInverse.injective (g := pull (pointed g) m)
    (pull_inverse _ _ h m)

open JointGeometry.Cartan.Specs (regrade)
open JointGeometry.Homology.Specs (HCR)

abbrev shift {P : Pair.{0}} {a b : ℕ} (h : a = b) (x : H P a) : H P b :=
  regrade (fun j => HCR k P j) h x

lemma shift_ne {P : Pair.{0}} {a b : ℕ} (h : a = b) (x : H P a) :
    shift h x ≠ 0 ↔ x ≠ 0 := by subst b; rfl

lemma shift_pull {P Q : Pair.{0}} {a b : ℕ} (h : a = b) (f : P ⟶ Q) (x : H Q a) :
    pull f b (shift h x) = shift h (pull f a x) := by subst b; rfl

lemma reorder_product (h : FirstDegree X p) (l : FirstDegree Y q)
    (rx : Nonempty (Retraction X)) (ry : Nonempty (Retraction Y))
    {f : BasedMap (sq (smash X Y)) (smash (sq X) (sq Y))} (hf : Reorders f)
    {a : Class X p} {b : Class Y q} {aa bb c v w}
    (ha : ProductClass X X p p a a aa) (hb : ProductClass Y Y q q b b bb)
    (hc : ProductClass X Y p q a b c)
    (hv : ProductClass (sq X) (sq Y) (p+p) (q+q) aa bb v)
    (hw : ProductClass (smash X Y) (smash X Y) (p+q) (p+q) c c w) :
    shift (show (p+p)+(q+q) = (p+q)+(p+q) by omega) (pull (pointed f) _ v) = w := by
  have r := retract_smash rx ry
  have m := h.smash_product l rx ry
  have small := (m.smash_product m r r).small_coh
  have nz : pull (pointed f) _ v ≠ 0 ↔ v ≠ 0 := by
    exact not_congr ⟨fun e => reorder_injective hf _ (e.trans (map_zero _).symm),
      fun e => e.symm ▸ map_zero _⟩
  have eq : shift (show (p+p)+(q+q) = (p+q)+(p+q) by omega)
      (pull (pointed f) _ v) ≠ 0 ↔ w ≠ 0 := by
    rw [shift_ne,nz,product_ne (retract_smash rx rx) (retract_smash ry ry) hv,
      product_ne rx rx ha,product_ne ry ry hb,product_ne r r hw,product_ne rx ry hc]
    simp
  by_cases e : w = 0
  · exact (not_not.mp (fun n => eq.mp n e)).trans e.symm
  exact small _ _ (eq.mpr e) e

lemma cgSq (X : BasedSpace.{0}) : UCompactlyGeneratedSpace.{0} (sq X) :=
  uCompactlyGeneratedSpace_of_coinduced (quot X X).continuous (quot X X).eq_coinduced

lemma based_fiber (D : Double X) [UCompactlyGeneratedSpace.{0} D.data.W]
    (e : E) {a : Class X p} {z} (hz : BasedLift D e p a z) :
    ProductClass X X p p a a (pull (pointed (incl D.data e)) _ z) := by
  obtain ⟨b,t,hb,ht,hz⟩ := hz
  obtain ⟨j,hj,he⟩ := PowerLift.tagMap D.data e
  have eq : pointed (incl D.data e) = j ≫ t := by
    apply PairMap.ext
    rw [show (j ≫ t).map = j.map ≫ t.map from rfl,ht]
    exact TopCat.ext fun x => (he x).symm
  rw [eq,← comp,hz,comp,hj]
  exact hb e

lemma same_sheet {U : BasedSpace.{0}} (D : Double X) (B : Double U)
    (φ : D.data.G →* B.data.G) (he : φ τ = τ) (g : D.data.G) (t : D.data.E) :
    ContinuousMap.id E (g • t) = φ g • (show B.data.E from t) := by
  rcases dichotomy g with rfl|rfl
  · rw [map_one,one_smul,one_smul]; rfl
  · rw [he]
    have hp : projection (show D.data.E from (show D.data.G from τ) • t) = projection t :=
      (D.sheets t _).mpr (.inr rfl)
    rcases (B.sheets t _).mp hp with e|e
    · have eq : (show D.data.G from τ) = 1 :=
        IsCancelSMul.right_cancel _ _ t (e.trans (one_smul D.data.G t).symm)
      exact (show τ ≠ 1 by decide) eq |>.elim
    · exact e

def transposer (D : Double X) : BasedMap (sq X) (sq X) :=
  ⟨(act D.data τ).map.hom,D.fixed τ⟩

lemma products_aux (firstK : ∀ n, FirstDegree (K n) n)
    (retK : ∀ n, Nonempty (Retraction (K n))) : UniversalSquaresSpec.products := by
  intro p q hp hq D B T e
  let φ : T.data.G →* D.data.G := MonoidHom.id C₂
  let ψ : T.data.G →* B.data.G := MonoidHom.id C₂
  let : UCompactlyGeneratedSpace.{0} T.data.W := cgSq _
  let : UCompactlyGeneratedSpace.{0} D.data.W := cgSq _
  let : UCompactlyGeneratedSpace.{0} B.data.W := cgSq _
  obtain ⟨f,hf,he⟩ := PowerLift.rearrangement.2 (K p) (K q)
  have eq : ∀ (g:T.data.G) (w:T.data.W) (x:D.data.W) (y:B.data.W),
      f w = smashPoint D.data.W B.data.W x y →
      f (g • w) = smashPoint D.data.W B.data.W (φ g • x) (ψ g • y) := by
    intro g w x y H
    rcases dichotomy g with rfl|rfl
    · rw [map_one,map_one,one_smul,one_smul,one_smul]
      exact H
    · exact he (transposer T) (transposer D) (transposer B) T.swap D.swap B.swap w x y H
  obtain ⟨F,hF,prod⟩ := PowerLift.sharedProduct T.data D.data B.data
    (regular D (retK p)) (regular B (retK q)) φ ψ (ContinuousMap.id E) (ContinuousMap.id E)
    f (same_sheet T D φ rfl) (same_sheet T B ψ rfl) eq e
  refine ⟨F,fun t x y x' y' => hF t _ _ _ (hf x y x' y'),?_⟩
  intro a b z w hz hw
  obtain ⟨v,⟨hv,u,⟨hu,comm⟩,_⟩,_⟩ := prod (p+p) (q+q) z w
  obtain ⟨c,hc,_⟩ := PowerLift.uniqueProduct (retK p) (retK q) p q a b
  have r := retract_smash (retK p) (retK q)
  have h := (firstK p).smash_product (firstK q) (retK p) (retK q)
  obtain ⟨bot,reg,hb⟩ := unique_lift T (by omega : 0 < p+q) h r c
  obtain ⟨l,hl,ul⟩ := based_of_lifts T e _ c reg hb
  refine ⟨c,v,hc,hv,l,hl,ul,?_⟩
  apply (PowerLift.orbitRestriction T.data reg _ bot e).1
  change _ = pull _ _ (shift _ (pull (pointed F) _ v))
  rw [shift_pull,comm]
  exact (reorder_product (firstK p) (firstK q) (retK p) (retK q) hf
    (based_fiber D e hz) (based_fiber B e hw) hc hu (based_fiber T e hl)).symm

section EM
open EMSmashDetection (co extN relI πn modelExists splitπ coIso cycleZero valueZero)
open EMLetters (dual)
open Opposite HomologicalComplex
open P202.ThomClass (nonnegativeExtendHomotopyEquiv)

lemma K_low (n i : ℕ) (hi : i < n) : Subsingleton (Hom (K n) i) := by
  obtain ⟨m⟩ := modelExists k n
  obtain ⟨a,ha⟩ := m.equiv
  obtain ⟨s,hs⟩ := splitπ (K n)
  let F := co k (i : ℤ)
  have him : Mono (F.map (extN.map (πn (K n))).op) := by
    have eq : F.map (extN.map (πn (K n))).op ≫ F.map (extN.map s).op = 𝟙 _ := by
      rw [← Functor.map_comp,← op_comp,← extN.map_comp,hs,extN.map_id,op_id,
        CategoryTheory.Functor.map_id]
    exact mono_of_mono_fac eq
  have he : IsIso (F.map (extN.map m.r).op) := by
    rw [← ha]
    exact coIso _ _ (Ordinary.isoOfEquiv (nonnegativeExtendHomotopyEquiv ℤ a) k)
  have hm : Mono (F.map (extN.map m.d).op) := by
    unfold EMSmashDetection.Model.d
    rw [extN.map_comp,op_comp,F.map_comp]
    infer_instance
  let C := extN.obj (EMSmashDetection.rc (K n))
  have zero (x : F.obj (op C)) : x = 0 := by
    apply (ModuleCat.mono_iff_injective (F.map (extN.map m.d).op)).mp hm
    rw [map_zero]
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((dual C k).homologyπ (i : ℤ))).mp
      inferInstance x
    apply cycleZero
    apply (valueZero m.d i _).mpr
    intro y
    rw [m.below i hi]
    exact map_zero _
  have sub : Subsingleton (F.obj (op C)) := ⟨fun x y => (zero x).trans (zero y).symm⟩
  have inj := (ModuleCat.mono_iff_injective (F.map (relI (K n)).hom.op)).mp inferInstance
  obtain ⟨e⟩ := ProductsCoefficients.extended_exists.{0,0} k
  apply (low_iff (K n) i).mpr
  have sub' : Subsingleton (EMRepresentSpec.H (K n) k i) :=
    ⟨fun x y => inj (sub.elim _ _)⟩
  exact ((e.toComparison.rel (pt (K n))).coh i).symm.injective.subsingleton

open EMNormalization (letter letter_apply letter_eq)
open EMRepresentSpec (pullH)

lemma K_small {ι : EMRepresentSpec.Family.{0}} (hr : EMRepresentSpec.Represents ι) (n : ℕ) :
    SmallGroup (Hom (K n) n) := by
  let f := letter n (1 : k)
  let g := pullH f k n
  have inj : Function.Injective g := by
    intro x y e
    apply EMLetters.detect k k n
    intro a j hj
    rw [letter_eq hj]
    rcases (by decide : ∀ a : k, a = 0 ∨ a = 1) a with rfl|rfl
    · let c : BasedMap (LinearizeSpec.S.{0} n) (LinearizeSpec.S n) :=
        ⟨ContinuousMap.const _ (LinearizeSpec.S n).point,rfl⟩
      have he : letter n (0 : k) = f.comp c := by
        apply BasedMap.ext
        intro t
        exact (letter_apply _ _).trans ((map_zero (EMRepresentSpec.symb k n t)).trans
          f.point_eq.symm)
      rw [he,EMNormalization.pull_comp,EMNormalization.pull_comp,e]
    · exact e
  have hs : SmallGroup k := by unfold SmallGroup; decide
  let b := EMNormalization.raw hr k n
  have ht := hs.of_surj b b.surjective (map_zero _)
  have hm := ht.of_inj g inj (map_zero _)
  obtain ⟨e⟩ := ProductsCoefficients.extended_exists.{0,0} k
  let u := (e.toComparison.rel (pt (K n))).coh n
  have hc : SmallGroup (Class (K n) n) := hm.of_surj u u.surjective (map_zero _)
  exact SmallGroup.of_dual (hc.of_surj _ (evalEquiv (K n) n).surjective (map_zero _))

end EM

lemma K_first (n : ℕ) : FirstDegree (K n) n := by
  obtain ⟨_,_,hr,_⟩ := EMRepresent.classification.{0}
  exact ⟨K_low n,K_small hr n⟩

lemma K_ret (n : ℕ) : Nonempty (Retraction (K n)) :=
  PowerLift.smashRetraction.1 _ (EMLetters.cells k n)

theorem lifts : UniversalSquaresSpec.lifts :=
  fun n hn D a => unique_lift D hn (K_first n) (K_ret n) a

theorem based : UniversalSquaresSpec.based := based_of_universal lifts

theorem fourRestriction : UniversalSquaresSpec.fourRestriction := by
  intro n hn a D h hd
  obtain ⟨b,u⟩ := four_lift hn (K_first n) (K_ret n) a D h hd
  refine ⟨b,u,?_⟩
  intro B j _ φ l f hl hf he
  exact four_natural n a D B h j φ l f hl hf he hd.1

end BottomDegree

theorem products : UniversalSquaresSpec.products := products_aux K_first K_ret


section Expansion
open P202Specs.CupProduct (Cochain cocycleValue hPullback pullback)
open P202.CupProduct (cocycleValue_add cocycleValue_pullback hPullback_homologyπ)
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.RealProjectiveRing (cupPower)
open P202.Cohomology.RealProjectiveRing (cupPower_one cupPower_homogeneous cupPower_natural)
open JointGeometry.Squares.Specs
open JointGeometry.HigherDiagonals.Specs (Operation)
open JointGeometry.Homology.Specs (HC cohomologyCross)
open RealProjective (xClass χ)
open JointGeometry.Cartan.Specs (regrade)

abbrev μ := P202.CupProduct.naturalCupRing.{0,0} k P202.EilenbergZilber.equivalence

lemma x_generates (j : ℕ) : Function.Bijective (fun r : k => r • cupPower (μ.ring RP) xClass j) := by
  obtain ⟨u,_,_,_,gen,_⟩ := RealProjective.calculation μ
  obtain ⟨r,hr⟩ := (gen 1).2 xClass
  rcases (by decide : ∀ a : k, a = 0 ∨ a = 1) r with rfl|rfl
  · simp only [zero_smul] at hr
    exact (RealProjective.nonzero_finite 1 le_rfl (by rw [← hr,map_zero])).elim
  · simp only [one_smul,cupPower_one] at hr
    rw [← hr]
    exact gen j

abbrev starOf (X : TopCat.{0}) := DirectSum.of (P202Specs.CupProduct.H k X)
variable {X Y : TopCat.{0}} {p q n : ℕ}
local instance graded (X : TopCat.{0}) : DirectSum.GRing (P202Specs.CupProduct.H k X) :=
  (μ.ring X).gradedRing

lemma star_mul (x : Abs X p) (y : Abs X q) :
    starOf X (p+q) ((μ.ring X).product p q x y) = starOf X p x * starOf X q y := by
  unfold starOf
  rw [DirectSum.of_mul_of,(μ.ring X).product_eq]

lemma star_cast (h : p = q) (x : Abs X p) :
    starOf X q (regrade (fun j => HC k X j) h x) = starOf X p x := by subst q; rfl


abbrev πc (X : TopCat.{0}) (n : ℕ) := (AComplex X).homologyπ (n : ℤ)
abbrev Cy (X : TopCat.{0}) (n : ℕ) := (AComplex X).cycles (n : ℤ)

lemma horner_sum {D : ∀ i, Operation.{0} i} {A R U} (laws : Laws D A R U)
    (a : Cy X n) (u : Cy X 1) (j : ℕ) :
    ∃ b : Cy X (n+j), cocycleValue k X _ b =
      horner D (cocycleValue k X 1 u) (cocycleValue k X n a) j ∧
      starOf X (n+j) (πc X _ b) = ∑ i : Fin (j+1),
        starOf X (n+i.val) (A X n i.val (πc X n a)) * starOf X 1 (πc X 1 u) ^ (j-i.val) := by
  induction j with
  | zero =>
    obtain ⟨b,hb,he⟩ := laws.absolute_represents X n 0 a
    refine ⟨b,hb,?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_add,Fin.val_last,Nat.sub_zero,pow_zero,mul_one]
    exact congrArg (starOf X n) he.symm
  | succ j ih =>
    obtain ⟨b,hb,he⟩ := ih
    obtain ⟨c,hc,hc'⟩ := laws.absolute_represents X n (j+1) a
    obtain ⟨d,hd,hd'⟩ := (μ.ring X).represents (n+j) 1 b u
    refine ⟨c+d,?_,?_⟩
    · erw [cocycleValue_add,hc,hd,hb,horner]
    rw [map_add,map_add,Fin.sum_univ_castSucc,add_comm]
    apply congrArg₂ (· + ·)
    · change starOf X ((n+j)+1) (πc X ((n+j)+1) d) = _
      rw [← hd',star_mul,he,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_castSucc,show j+1-i.val = (j-i.val)+1 by omega,pow_succ,mul_assoc]
    · simp only [Fin.val_last,Nat.sub_self,pow_zero,mul_one]
      exact congrArg (starOf X _) hc'.symm

lemma polynomial_star {D : ∀ i, Operation.{0} i} {A R U} (laws : Laws D A R U)
    (x : Abs X n) :
    starOf _ (n+n) (polynomial μ xClass A X n x) =
      ∑ i : Fin (n+1), starOf _ (n+i.val)
        (A (productSpace X RP) n i.val (hPullback k (fstMap X RP) n x)) *
        starOf _ 1 (hPullback k (sndMap X RP) 1 xClass) ^ (n-i.val) := by
  unfold polynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_cast]
  let Z := productSpace X RP
  have eq : A Z n i.val (hPullback k (fstMap X RP) n x) =
      hPullback k (fstMap X RP) (n+i.val) (A X n i.val x) :=
    laws.absolute_natural (fstMap X RP) n i.val x
  change starOf Z _ ((μ.ring Z).product _ _
    (hPullback k (fstMap X RP) _ (A X n i.val x))
    (hPullback k (sndMap X RP) _ (cupPower (μ.ring RP) xClass (n-i.val)))) = _
  rw [star_mul,eq,cupPower_natural]
  exact congrArg (_ * ·) (cupPower_homogeneous Z (μ.ring Z) _ _).symm

abbrev pc (f : X ⟶ Y) (n : ℕ) :=
  HomologicalComplex.cyclesMap ((P202Specs.CohomologyPairs.ordinaryCochainFunctor k k).map f.op) (n : ℤ)

lemma expansion {D : ∀ i, Operation.{0} i} {A R U} (laws : Laws D A R U)
    (a : Cy X n) (b : Cy (productSpace X RP) (n+n))
    (hb : cocycleValue k _ (n+n) b =
      horner D (pullback k (sndMap X RP) 1 χ)
        (pullback k (fstMap X RP) n (cocycleValue k X n a)) n) :
    πc _ (n+n) b = polynomial μ xClass A X n (πc X n a) := by
  apply DirectSum.of_injective (β := P202Specs.CupProduct.H k (productSpace X RP)) (n+n)
  obtain ⟨c,hc,he⟩ := horner_sum laws (n := n) (pc (fstMap X RP) n a)
    (pc (sndMap X RP) 1 RealProjective.coc) n
  have e : b = c := by
    apply P202.CupProduct.cocycleValue_injective k _ (n+n)
    unfold pc at hc
    rw [hb,hc,cocycleValue_pullback,cocycleValue_pullback]
    simp only [RealProjective.coc,P202.CupProduct.cocycleValue_cycleOfCochain]
  subst b
  refine he.trans ((polynomial_star laws (πc X n a)).trans ?_).symm
  unfold πc xClass
  erw [hPullback_homologyπ,hPullback_homologyπ]

open P202Specs.RelativeSingularChains (Pair)

lemma forget_natural {P Q : Pair.{0}} (f : P ⟶ Q) (x : H Q n) :
    forget P n (pull f n x) = hPullback k f.map n (forget Q n x) :=
  congrArg (fun g : H Q n ⟶ Abs P.space n => g x)
    (P202.AlexanderDuality.relativeToAbsolute_naturality k P Q f n)

lemma abs_comp {Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Abs Z n) :
    hPullback k (f ≫ g) n x = hPullback k f n (hPullback k g n x) :=
  congrArg (fun h : Abs Z n ⟶ Abs X n => h x)
    ((P202Specs.CohomologyPairs.ordinaryCohomologyFunctor k k (n : ℤ)).map_comp g.op f.op)

open JointGeometry.HigherDiagonals.Specs (Coherent)

def CartesianIdentity (D : ∀ i, Operation.{0} i) (ι : Family) (M : Change) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (B : Double (K n)) b, Lifts B n (fundamental ι M n) b →
    ∀ q : borel (cartesian B) ⟶ borel B.data,
    (proj (cartesian B)).map ≫ q.map = forgetProduct B ≫ (proj B.data).map →
    ∃ (a : Cy (K n).space n) (c : Cy (borel (cartesian B)).space (n+n)),
      πc _ n a = forget _ n (fundamental ι M n) ∧
      πc _ (n+n) c = hPullback k q.map (n+n) (forget _ _ b) ∧
      pullback k (proj (cartesian B)).map (n+n) (cocycleValue k _ (n+n) c) =
        upstairs D B (cocycleValue k _ n a)

lemma comparison_of_cartesian {D : ∀ i, Operation.{0} i} {A R U} {ι : Family} {M : Change}
    (hD : Coherent D) (laws : Laws D A R U) (h : CartesianIdentity D ι M) :
    Comparison ι M A μ xClass := by
  rintro n hn B b hb W ⟨C⟩ f δ hd
  obtain ⟨t,⟨ht,_⟩,_⟩ := cwComparison W C
  let : UCompactlyGeneratedSpace.{0} W :=
    (basedCW_isCGWH (BasedCW.mk W C.val.hausdorff t ht)).1
  obtain ⟨q,hq,hdiag⟩ := collapse_borel B
  obtain ⟨a,c,ha,hc,he⟩ := h n hn B b hb q hq
  obtain ⟨d,hd'⟩ := cartesian_diagonal B f
  have eq : δ = d ≫ q.map := (diagonals _ B W ⟨C⟩ f).unique hd (hdiag f d hd')
  rw [eq,abs_comp,← hc,forget_natural,← ha]
  unfold πc
  erw [hPullback_homologyπ,hPullback_homologyπ]
  apply expansion laws
  rw [cocycleValue_pullback,cocycleValue_pullback,pull_comp]
  exact diagonal_descent D hD B f _ d hd' _ he

lemma comparison_reduction
    (h : ∀ (D : ∀ i, Operation.{0} i) (ι : Family) (M : Change),
      Coherent D → JointGeometry.HigherDiagonals.Specs.IsAlexanderWhitney (D 0) →
      CartesianIdentity D ι M) : UniversalSquaresSpec.comparison := by
  obtain ⟨ι,hi,hr,_⟩ := EMRepresent.classification.{0}
  obtain ⟨D,A,R,U,M,hD,haw,l,ex,i,s,c,r,cu,cr,co⟩ := CupSquares.squares.{0}
  exact ⟨ι,D,A,R,U,M,μ,xClass,hi,hr,hD,haw,l,ex,i,s,c,r,cu,cr,co,
    RealProjective.detects,x_generates,comparison_of_cartesian hD l (h D ι M hD haw)⟩

end Expansion

section InvariantPrimitive
open P202Specs.CupProduct (Cochain delta cup pullback oneCochain)
open P202Specs.SingularChains (chainMap)

variable {X Y : TopCat.{0}} {n : ℕ}

lemma pull_identity (z : Cochain k X n) : pullback k (𝟙 X) n z = z := by
  apply (Finsupp.basisSingleOne : Module.Basis _ k (P202Specs.SingularChains.Chains k X n)).ext
  intro t
  rw [Finsupp.coe_basisSingleOne,pull_single]
  rfl

lemma delta_natural (f : X ⟶ Y) (a : Cochain k Y n) :
    pullback k f (n+1) (delta k Y n a) = delta k X n (pullback k f n a) := by
  apply LinearMap.ext
  intro x
  exact congrArg a (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((chainMap k k f).comm (n+1) n)) x)

def Primitive (X : TopCat.{0}) (P : ∀ n, Cochain k X n → Prop) :
    ∀ n, Cochain k X n → Prop
  | 0, z => z = 0
  | i+1, z => ∃ y, P i y ∧ delta k X i y = z

/-- Correct a primitive one degree at a time. Its norm is a cocycle,
and a primitive of the norm can itself be made invariant by induction. -/
lemma invariant_primitive (f : X ⟶ X) (hf : f ≫ f = 𝟙 X)
    (s : Cochain k X 0) (hs : pullback k f 0 s = oneCochain k X + s)
    (P : ∀ i, Cochain k X i → Prop)
    (norm : ∀ i z, P i z → P i (z + pullback k f i z))
    (low : ∀ i, i ≤ n → ∀ z, P i z → delta k X i z = 0 → Primitive X P i z)
    (a : Cochain k X n) (ha : P n a)
    (hi : pullback k f (n+1) (delta k X n a) = delta k X n a) :
    ∃ b, pullback k f n b = b ∧ delta k X n b = delta k X n a := by
  induction n with
  | zero =>
    have h := low 0 le_rfl _ (norm _ _ ha) (by
      rw [map_add,← delta_natural,hi,ZModModule.add_self])
    change a + pullback k f 0 a = 0 at h
    exact ⟨a,add_left_cancel (h.trans (ZModModule.add_self a).symm),rfl⟩
  | succ i ih =>
    obtain ⟨t,ht,dt⟩ := low (i+1) le_rfl _ (norm _ _ ha) (by
      rw [map_add,← delta_natural,hi,ZModModule.add_self])
    have h : pullback k f (i+1) (delta k X i t) = delta k X i t := by
      rw [dt,map_add,pull_comp,hf,pull_identity,add_comm (pullback k f _ a)]
    obtain ⟨b,hb,db⟩ := ih (fun j hj => low j (by omega)) t ht h
    let c := cup k X i 0 b s
    have eq : pullback k f i c = b + c := by
      unfold c
      erw [P202.CupProduct.cup_natural k f i 0,hb,hs,map_add]
      exact congrArg (· + c) (P202.CupProduct.cup_unit k X i b).2
    refine ⟨a + delta k X i c,?_,?_⟩
    · rw [map_add,delta_natural,eq,map_add,db,dt,← add_assoc,add_left_comm _ a,
        ZModModule.add_self,add_zero]
    · have e : delta k X (i+1) (delta k X i c) = 0 :=
        LinearMap.congr_fun (P202.CupProduct.delta_squared k X i) c
      rw [map_add,e,add_zero]

variable {V : BasedSpace.{0}} (B : Double V)
abbrev ECart := (up (cartesian B)).space
abbrev reflect := (PowerLift.deck (cartesian B) τ).map
lemma twice : reflect B ≫ reflect B = 𝟙 (ECart B) := by
  apply TopCat.ext
  intro z
  let g : (cartesian B).G := τ
  change g • (g • z) = z
  rw [← mul_smul,show g*g = 1 from (by decide : τ*τ = 1),one_smul]

lemma detect_boundary (P : ∀ i, Cochain k (ECart B) i → Prop)
    (norm : ∀ i z, P i z → P i (z + pullback k (reflect B) i z))
    (low : ∀ i, i ≤ n → ∀ z, P i z → delta k _ i z = 0 → Primitive _ P i z)
    (z : Cy (borel (cartesian B)).space (n+1))
    (a : Cochain k (ECart B) n) (ha : P n a)
    (hd : delta k _ n a = pullback k (proj (cartesian B)).map (n+1)
      (P202Specs.CupProduct.cocycleValue k _ (n+1) z)) : πc _ (n+1) z = 0 := by
  let A := cartesian B
  have he : reflect B ≫ (proj A).map = (proj A).map :=
    TopCat.ext fun _ => (PowerLift.covering A).apply_eq_iff_mem_orbit.mpr ⟨τ,rfl⟩
  have hs : pullback k (reflect B) 0 (pullback k (param B) 0 sheetCochain) =
      oneCochain k (ECart B) + pullback k (param B) 0 sheetCochain := by
    unfold reflect
    rw [pull_comp,sheet_action,← pull_comp,sheet_swap,map_add,
      P202.CupProduct.oneCochain_pullback]
  obtain ⟨b,hb,db⟩ := invariant_primitive _ (twice B) _ hs P norm low a ha
    (by rw [hd,pull_comp,he])
  have inv : ∀ g, pullback k (PowerLift.deck A g).map n b = b := by
    intro g
    rcases dichotomy g with rfl|rfl
    · rw [show (PowerLift.deck A 1).map = 𝟙 _ from TopCat.ext fun x => one_smul A.G x]
      exact pull_identity _
    · exact hb
  obtain ⟨c,hc⟩ := descend_cochain A b inv
  apply (P202.CupProduct.homologyπ_eq_zero_iff_positive k _ n z).mpr
  refine ⟨c,orbit_pull_injective A _ ?_⟩
  rw [delta_natural,hc,db,hd]

open P202Specs.CupProduct (cocycleValue)
open P202.CupProduct (cocycleValue_pullback hPullback_homologyπ cycleOfCochain)

def eraseLeft : ECart B ⟶ ECart B :=
  let z : BasedMap V V := ⟨ContinuousMap.const _ V.point,rfl⟩
  let L := (SmashComparison.km z (BasedMap.id V)).map
  TopCat.ofHom ⟨fun x => (x.1,L x.2),continuous_fst.prodMk (L.hom.continuous.comp continuous_snd)⟩

def eraseRight : ECart B ⟶ ECart B :=
  let z : BasedMap V V := ⟨ContinuousMap.const _ V.point,rfl⟩
  let R := (SmashComparison.km (BasedMap.id V) z).map
  TopCat.ofHom ⟨fun x => (x.1,R x.2),continuous_fst.prodMk (R.hom.continuous.comp continuous_snd)⟩

def OnAxes (i : ℕ) (a : Cochain k (ECart B) i) : Prop :=
  pullback k (eraseLeft B) i a = 0 ∧ pullback k (eraseRight B) i a = 0

lemma norm_axes (i : ℕ) (z : Cochain k (ECart B) i) (h : OnAxes B i z) :
    OnAxes B i (z + pullback k (reflect B) i z) := by
  constructor
  · rw [map_add,h.1,pull_comp,show eraseLeft B ≫ reflect B = reflect B ≫ eraseRight B from
      TopCat.ext fun _ => rfl,← pull_comp,h.2,map_zero,zero_add]
  · rw [map_add,h.2,pull_comp,show eraseRight B ≫ reflect B = reflect B ≫ eraseLeft B from
      TopCat.ext fun _ => rfl,← pull_comp,h.1,map_zero,zero_add]

lemma relative_primitive (z : Cy (ECart B) n)
    (h : OnAxes B n (cocycleValue k _ n z)) (hz : πc _ n z = 0) :
    Primitive _ (OnAxes B) n (cocycleValue k _ n z) := by
  cases n with
  | zero =>
    have e := (P202.CupProduct.homologyπ_eq_zero_iff_zero k _ z).mp hz
    subst z
    exact P202.CupProduct.cocycleValue_zero k _ 0
  | succ i =>
    obtain ⟨c,hc⟩ := (P202.CupProduct.homologyπ_eq_zero_iff_positive k _ i z).mp hz
    let a := c - pullback k (eraseLeft B) i c
    have ha : pullback k (eraseLeft B) i a = 0 := by
      unfold a
      rw [map_sub,pull_comp,show eraseLeft B ≫ eraseLeft B = eraseLeft B from
        TopCat.ext fun _ => rfl,sub_self]
    have hd : delta k _ i a = cocycleValue k _ (i+1) z := by
      unfold a
      rw [map_sub,← delta_natural,hc,h.1,sub_zero]
    refine ⟨a - pullback k (eraseRight B) i a,⟨?_,?_⟩,?_⟩
    · rw [map_sub,ha,pull_comp,show eraseLeft B ≫ eraseRight B = eraseRight B ≫ eraseLeft B from
        TopCat.ext fun _ => rfl,← pull_comp,ha,map_zero,sub_self]
    · rw [map_sub,pull_comp,show eraseRight B ≫ eraseRight B = eraseRight B from
        TopCat.ext fun _ => rfl,sub_self]
    · rw [map_sub,← delta_natural,hd,h.2,sub_zero]

def AxisVanishing (m : ℕ) : Prop :=
  ∀ i, i < m → ∀ z : Cy (ECart B) i,
    OnAxes B i (cocycleValue k _ i z) → πc _ i z = 0

lemma detect_axes (low : AxisVanishing B n) (z : Cy (borel (cartesian B)).space n)
    (h : OnAxes B n (pullback k (proj (cartesian B)).map n (cocycleValue k _ n z)))
    (hz : P202Specs.CupProduct.hPullback k (proj (cartesian B)).map n (πc _ n z) = 0) :
    πc _ n z = 0 := by
  let f := (proj (cartesian B)).map
  have hh : πc _ n (pc f n z) = 0 := (hPullback_homologyπ k f n z).symm.trans hz
  have e : cocycleValue k _ n (pc f n z) = pullback k f n (cocycleValue k _ n z) :=
    cocycleValue_pullback k f n z
  have p := relative_primitive B (pc f n z) (e.symm ▸ h) hh
  rw [e] at p
  cases n with
  | zero =>
    have w : cocycleValue k _ 0 z = 0 :=
      orbit_pull_injective _ _ (Eq.trans p (map_zero _).symm)
    have ez := P202.CupProduct.cocycleValue_injective k _ 0
      (w.trans (P202.CupProduct.cocycleValue_zero k _ 0).symm)
    rw [ez,map_zero]
  | succ i =>
    obtain ⟨a,ha,da⟩ := p
    apply detect_boundary B _ (norm_axes B) _ z a ha da
    intro j hj y hy dy
    let c := cycleOfCochain k _ j y dy
    have hc : cocycleValue k _ j c = y := P202.CupProduct.cocycleValue_cycleOfCochain k _ j y dy
    have h' : OnAxes B j (cocycleValue k _ j c) := hc.symm ▸ hy
    exact hc ▸ relative_primitive B c h' (low j (by omega) c h')

end InvariantPrimitive

open JointGeometry.Squares.Specs (AComplex)
section AxisCohomology
open P202Specs.CupProduct (Cochain delta pullback cocycleValue hPullback)
open P202Specs.RelativeCupProduct (TwoSubspaces sumCochains sumToAbsolute unionComparison)
open P202Specs.CohomologyPairs (vanishingCochains)
open P202.RelativeCupProduct
open P202.CupProduct (cocycleValue_pullback hPullback_homologyπ)
open HomologicalComplex
variable {X : BasedSpace.{0}} {i n : ℕ}

lemma vanishing_union (D : TwoSubspaces.{0}) (hD : D.IsOpen)
    (low : Subsingleton (H D.unionPair i)) (z : Cy D.space i)
    (hl : pullback k D.leftPair.inclusion i (cocycleValue k _ i z) = 0)
    (hr : pullback k D.rightPair.inclusion i (cocycleValue k _ i z) = 0) :
    πc _ i z = 0 := by
  let C := sumCochains k D
  let f := sumToAbsolute k D
  let a := sumCochainOfVanishing k D i (cocycleValue k _ i z) hl hr
  have ha : sumValueLinear k D i a = cocycleValue k _ i z :=
    sumCochainOfVanishing_value k D i _ hl hr
  have da : C.d (i : ℤ) ((i+1 : ℕ) : ℤ) a = 0 := by
    apply sumValueLinear_injective k D (i+1)
    rw [sumValueLinear_d,map_zero,ha,P202.CupProduct.cocycleValue_delta]
  let b := cycleOfElement k C i a da
  have hb : cyclesMap f (i : ℤ) b = z := by
    apply P202.CupProduct.cocycleValue_injective k D.space i
    unfold cocycleValue
    rw [show (AComplex D.space).iCycles (i : ℤ) (cyclesMap f (i : ℤ) b) =
      f.f (i : ℤ) (C.iCycles (i : ℤ) b) from congrArg (fun g => g b) (cyclesMap_i f _)]
    unfold b
    rw [iCycles_cycleOfElement]
    exact ha
  have := P202.RelativeCupProduct.comparison k D hD (i : ℤ)
  have h : Subsingleton (C.homology (i : ℤ)) :=
    ((ConcreteCategory.isIso_iff_bijective (homologyMap (unionComparison k D) (i : ℤ))).mp
      this).2.subsingleton
  rw [← hb]
  change (AComplex _).homologyπ (i : ℤ) (cyclesMap f _ b) = 0
  have e := congrArg (fun g => g b) (homologyπ_naturality f (i : ℤ))
  change homologyMap f _ (C.homologyπ (i : ℤ) b) = _ at e
  rw [Subsingleton.elim (C.homologyπ (i : ℤ) b) 0,map_zero] at e
  exact e.symm

open SmashComparison (Ret isoPair pm ph ofIso smashIso)
open ProductsReducedKunneth (cb)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.CohomologyPairs (ordinaryCochainFunctor ordinaryCohomologyFunctor)

lemma abs_retract {P Q : Pair.{0}} {f : P ⟶ Q} {g : Q ⟶ P}
    (h : P202Specs.PrismHomotopy.PairHomotopy (𝟙 P) (f ≫ g)) (i : ℕ) :
    Function.Injective (hPullback k g.map i) := by
  have e : (ordinaryCohomologyFunctor k k i).map (f.map ≫ g.map).op = 𝟙 _ :=
    ((P202.CohomologyPairs.homotopy_invariant k k).1 h.homotopy i).symm.trans
      ((ordinaryCohomologyFunctor k k i).map_id _)
  apply Function.LeftInverse.injective (g := hPullback k f.map i)
  intro a
  rw [← abs_comp]
  exact congrArg (fun g : Abs P.space i ⟶ Abs P.space i => g a) e

lemma forgetK_iso (X : BasedSpace.{0}) :
    IsIso ((ordinaryCochainFunctor k k).map (forgetK X X).map.op) := by
  have : IsIso (TopCat.toSSet.map (forgetK X X).map) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro m
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    let B := (kFat X X).space
    let C := (fat X X).space
    constructor
    · intro a b h
      apply (B.toSSetObjEquiv m).injective
      exact ContinuousMap.ext fun t => congrArg (fun c => C.toSSetObjEquiv m c t) h
    · intro a
      let T := Convexity.StdSimplex ℝ (Fin (m.unop.len+1))
      let : T2Space T := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
      let b : C(T,B) := ⟨C.toSSetObjEquiv m a,SmashComparison.toK (C.toSSetObjEquiv m a).continuous⟩
      refine ⟨(B.toSSetObjEquiv m).symm b,?_⟩
      apply (C.toSSetObjEquiv m).injective
      ext t
      change (forgetK X X).map (B.toSSetObjEquiv m ((B.toSSetObjEquiv m).symm b) t) = _
      rw [Equiv.apply_symm_apply]
      rfl
  have : IsIso ((P202Specs.SingularChains.ordinaryFunctor k k).map (forgetK X X).map) := by
    unfold P202Specs.SingularChains.ordinaryFunctor P202Specs.SingularChains.chainFunctor
    simp only [Functor.comp_map]
    infer_instance
  exact (P202Specs.CohomologyPairs.dualComplexFunctor k k (ComplexShape.down ℤ)).map_isIso
    ((P202Specs.SingularChains.ordinaryFunctor k k).map (forgetK X X).map).op

lemma collar_low (h : FirstDegree X n) (r : Nonempty (Retraction X)) (hi : i < n+n) :
    Subsingleton (H (wedgePair (pt X) (pt X)).unionPair i) := by
  have low := (low_iff _ _).mp ((h.smash_product h r r).low i hi)
  obtain ⟨x⟩ := r
  let R : Ret X := ⟨x.r,x.fix⟩
  obtain ⟨t⟩ := ProductsCoefficients.extended_exists.{0,0} k
  let e := t.toComparison
  have dt := cb k e (downProd X X)
    (isoPair _ (pm R.lift R.lift) (ph R.big R.big) (ph R.small R.small) k) i
  have := SmashComparison.forgetIso X X
  have dk := cb k e (forgetK X X) (ofIso _ k) i
  have dc := cb k e (collapse X X) (smashIso R R k) i
  have := dc.2.subsingleton
  have := dk.1.subsingleton
  exact dt.2.subsingleton

lemma axis_low [UCompactlyGeneratedSpace.{0} X] (B : Double X) (h : FirstDegree X n) (r : Nonempty (Retraction X)) :
    AxisVanishing B (n+n) := by
  intro i hi z hz
  obtain ⟨e⟩ := (inferInstance : Nonempty (cartesian B).E)
  let j := (inc (cartesian B) e).map
  let f := (forgetK X X).map
  let d := (downProd X X).map
  have := forgetK_iso X
  have iso : IsIso (pc f i) := by unfold pc f; infer_instance
  obtain ⟨b,hb⟩ := ((ConcreteCategory.isIso_iff_bijective (pc f i)).mp iso).2 (pc j i z)
  have he : pullback k f i (cocycleValue k _ i b) =
      pullback k j i (cocycleValue k _ i z) :=
    (cocycleValue_pullback k f i b).symm.trans
      ((congrArg (cocycleValue k _ i) hb).trans (cocycleValue_pullback k j i z))
  obtain ⟨hh⟩ := PowerLift.retract (cartesian B) e
  apply abs_retract hh i
  rw [map_zero]
  change hPullback k j i (πc _ i z) = 0
  have et : hPullback k j i (πc _ i z) = hPullback k f i (πc _ i b) :=
    (hPullback_homologyπ k j i z).trans ((congrArg (πc _ i) hb.symm).trans
      (hPullback_homologyπ k f i b).symm)
  rw [et]
  suffices πc _ i b = 0 by rw [this,map_zero]
  obtain ⟨x⟩ := r
  let R : Ret X := ⟨x.r,x.fix⟩
  apply abs_retract (ph R.small R.small) i
  rw [map_zero]
  refine (hPullback_homologyπ k d i b).trans ?_
  let D := wedgePair (pt X) (pt X)
  apply vanishing_union D (wedgeOpen _ _) (collar_low h ⟨x⟩ hi)
  · let l := D.leftPair.inclusion
    let m : X.space ⟶ (kFat X X).space :=
      TopCat.ofHom (Y := (kFat X X).space) ⟨fun t => (X.point,t),SmashComparison.toK
        (continuous_const.prodMk continuous_id)⟩
    let g : D.leftPair.sub ⟶ (kFat X X).space :=
      l ≫ d ≫ (TopCat.ofHom (Y := X.space) ⟨Prod.snd,continuous_snd⟩) ≫ m
    have u : l ≫ d = g ≫ f := by
      apply TopCat.ext
      intro t
      apply Prod.ext

      · exact (down X).mapsTo (show (l t).1 ∈ (thick X).subspace from t.property)
      · rfl
    have v : g ≫ j = (g ≫ j) ≫ eraseLeft B := TopCat.ext fun _ => rfl
    erw [cocycleValue_pullback,pull_comp,u,← pull_comp,he,pull_comp,v,← pull_comp,hz.1,map_zero]
  · let l := D.rightPair.inclusion
    let m : X.space ⟶ (kFat X X).space :=
      TopCat.ofHom (Y := (kFat X X).space) ⟨fun t => (t,X.point),SmashComparison.toK
        (continuous_id.prodMk continuous_const)⟩
    let g : D.rightPair.sub ⟶ (kFat X X).space :=
      l ≫ d ≫ (TopCat.ofHom (Y := X.space) ⟨Prod.fst,continuous_fst⟩) ≫ m
    have u : l ≫ d = g ≫ f := by
      apply TopCat.ext
      intro t
      apply Prod.ext
      · rfl
      · exact (down X).mapsTo (show (l t).2 ∈ (thick X).subspace from t.property)

    have v : g ≫ j = (g ≫ j) ≫ eraseRight B := TopCat.ext fun _ => rfl
    erw [cocycleValue_pullback,pull_comp,u,← pull_comp,he,pull_comp,v,← pull_comp,hz.2,map_zero]
end AxisCohomology

section FiberCalculation
open JointGeometry.Squares.Specs JointGeometry.Squares
open JointGeometry.HigherDiagonals.Specs
open P202Specs.CupProduct (Cochain delta cup cocycleValue hPullback pullback)
open P202.CupProduct (cycleOfCochain cocycleValue_pullback hPullback_homologyπ)
open private normalizedValue normalizedValue_add_self normalizedValue_closed normalizationPrimitive
  evalTensor evalTensor_map S₀ restrictNormalized from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Squares
variable {X : TopCat.{0}} {n : ℕ} (D : ∀ i, Operation.{0} i)

lemma coeff_top (h : IsAlexanderWhitney (D 0)) (a b : Cochain k X n) :
    coeff D a b n = cup k X n n (normalizedValue a) (normalizedValue b) := by
  have e : singularCupI D (p := n) (q := n) (m := n+n) (i := 0) rfl a b =
      cup k X n n (normalizedValue a) (normalizedValue b) := by
    apply LinearMap.ext
    intro c
    have hh := LinearMap.congr_fun (JointGeometry.HigherDiagonals.singularAlexanderWhitney
      (D 0) h X (n+n)) c
    change D 0 (S₀ X) (n+n) (((JointGeometry.HigherDiagonals.Specs.projection (S₀ X)).f (n+n)).hom c) =
      totalProjection X (n+n) (P202Specs.CupProduct.chainDiagonal k X (n+n) c) at hh
    change evalTensor (restrictNormalized a) (restrictNormalized b)
      (D 0 (S₀ X) (n+n) (((JointGeometry.HigherDiagonals.Specs.projection (S₀ X)).f (n+n)).hom c) ⟨(n,n),rfl⟩) = _
    rw [hh,P202.CupProduct.cup_diagonal]
    exact evalTensor_map (restrictNormalized a) (restrictNormalized b) _ _ _
  rw [coeff,dite_eq_left (le_refl _)]
  convert e using 2
  exact Nat.sub_self n

lemma normalized_class (hn : 0 < n) (a : Cy X n) :
    ∃ b : Cy X n, cocycleValue k X n b = normalizedValue (cocycleValue k X n a) ∧
      πc X n b = πc X n a := by
  cases n with
  | zero => omega
  | succ i =>
    have ha := P202.CupProduct.cocycleValue_delta k X (i+1) a
    let t := normalizedValue (cocycleValue k X (i+1) a)
    let b := cycleOfCochain k X (i+1) t (normalizedValue_closed _ ha)
    have hb : cocycleValue k X (i+1) b = t := P202.CupProduct.cocycleValue_cycleOfCochain _ _ _ _ _
    refine ⟨b,hb,?_⟩
    have hz : πc X (i+1) (b+a) = 0 := by
      apply (P202.CupProduct.homologyπ_eq_zero_iff_positive k X i _).mpr
      rw [P202.CupProduct.cocycleValue_add,hb]
      exact ⟨_,(normalizedValue_add_self _ ha).symm⟩
    rw [map_add] at hz
    exact add_right_cancel (hz.trans (ZModModule.add_self _).symm)

lemma tower_top (h : IsAlexanderWhitney (D 0)) (a b : Cochain k X n) :
    tower D 0 a b n = cup k X n n (normalizedValue a) (normalizedValue b) := by
  rw [← coeff_top D h]
  cases n <;> simp [tower,corrected]
  exact map_zero _

lemma tower_zero (s : Cochain k X 0) (a b : Cochain k X n) (h : a = 0 ∨ b = 0) (j : ℕ) :
    tower D s a b j = 0 := by
  have e (l : ℕ) : coeff D a b l = 0 ∧ coeff D b a l = 0 := by
    unfold coeff
    rcases h with rfl|rfl <;> simp
  induction j with
  | zero => simp [tower,corrected,(e 0).1,(e 0).2]; exact LinearMap.congr_fun (map_zero (cup k X _ 0)) s
  | succ j ih => rw [tower.eq_2,ih]; simp [corrected,(e _).1,(e _).2]; exact LinearMap.congr_fun (map_zero (cup k X _ 0)) s

lemma prod_nat {Y : TopCat.{0}} (f : X ⟶ Y) (a b : Abs Y n) :
    hPullback k f (n+n) ((μ.ring Y).product n n a b) =
      (μ.ring X).product n n (hPullback k f n a) (hPullback k f n b) :=
  P202.CupProduct.represented_product_natural k (fun T => (μ.ring T).product)
    (fun T => (μ.ring T).represents) f n n a b

variable {V : BasedSpace.{0}} (B : Double V)
open Top03.Products.Expected (fstPairMap sndPairMap)
open SmashComparison (Ret pm ph)

set_option maxHeartbeats 950000 in
lemma cartesian_product (r : Nonempty (Retraction V)) {a : Class V n} {b}
    (hb : ProductClass V V n n a a b) :
    hPullback k (collapse V V).map _ (forget (pt (sq V)) (n+n) b) =
      (μ.ring (kFat V V).space).product n n
        (hPullback k ((forgetK V V).map ≫ fstMap V.space V.space) n (forget (pt V) n a))
        (hPullback k ((forgetK V V).map ≫ sndMap V.space V.space) n (forget (pt V) n a)) := by
  obtain ⟨w,hw,he⟩ := hb
  rw [← forget_natural,hw,forget_natural,abs_comp,abs_comp,← prod_nat]
  apply congrArg
  obtain ⟨x⟩ := r
  let R : Ret V := ⟨x.r,x.fix⟩
  apply abs_retract (ph R.small R.small) (n+n)
  change pull (pm (down V) (down V)) (n+n) w = _ at he
  rw [← forget_natural,he,prod_nat,← abs_comp,← abs_comp]
  let P := pt V
  let l := fstPairMap (collar P) (collar P) ≫ retractCollar P
  let g := sndPairMap (collar P) (collar P) ≫ retractCollar P
  have e := (P202.RelativeCupProduct.cupProductOfComparison k
    P202.RelativeCupProduct.comparison).absolute (wedgePair P P) (wedgeOpen _ _) n n
    (pull l n a) (pull g n a) (μ.ring _)
  refine e.trans ?_
  exact congrArg₂ (fun u v => (μ.ring (wedgePair P P).space).product n n u v)
    (forget_natural l a) (forget_natural g a)

lemma zero_sheet : ∃ e : E,
    pullback k (inc (cartesian B) e).map 0 (pullback k (param B) 0 sheetCochain) = 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (cartesian B).E)
  let e := RealProjective.sectionPoint (RealProjectiveSpec.projection x)
  have he : RealProjective.sheet e = 0 := by
    unfold RealProjective.sheet
    rw [ite_eq_left (by unfold e; rw [RealProjective.section_eq])]
  refine ⟨e,?_⟩
  rw [pull_comp]
  apply (Finsupp.basisSingleOne : Module.Basis _ k
    (P202Specs.SingularChains.Chains k _ 0)).ext
  intro t
  rw [Finsupp.coe_basisSingleOne,pull_single,sheet_single,RealProjective.vertex_push]
  exact he

open HomologicalComplex
open P202Specs.CohomologyPairs (relativeCochains relativeToAbsolute)
open P202Specs.RelativeSingularChains (Pair)

lemma relative_rep (P : Pair.{0}) (x : H P n) :
    ∃ a : Cy P.space n, πc P.space n a = forget P n x ∧
      pullback k P.inclusion n (cocycleValue k _ n a) = 0 := by
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains k k P).homologyπ (n : ℤ))).mp inferInstance x
  let f := relativeToAbsolute k k P
  refine ⟨cyclesMap f (n : ℤ) b,?_,?_⟩
  · exact (congrArg (fun g => g b) (homologyπ_naturality f (n : ℤ))).symm
  · unfold cocycleValue
    erw [show (AComplex P.space).iCycles (n : ℤ) (cyclesMap f (n : ℤ) b) =
      f.f (n : ℤ) ((relativeCochains k k P).iCycles (n : ℤ) b)
      from congrArg (fun g => g b) (cyclesMap_i f _)]
    exact P202.RelativeCupProduct.relativeValue_vanishes k P n _

lemma off_subspace {P : Pair.{0}} (a : Cochain k P.space n)
    (h : pullback k P.inclusion n a = 0) (f : X ⟶ P.space)
    (hf : ∀ t, f t ∈ P.subspace) : pullback k f n a = 0 := by
  let g : X ⟶ P.sub := TopCat.ofHom ⟨fun x => ⟨f x,hf x⟩,f.hom.continuous.subtype_mk _⟩
  rw [show f = g ≫ P.inclusion from TopCat.ext fun _ => rfl,← pull_comp,h,map_zero]

lemma tower_axes (hD : Coherent D) (a : Cochain k V.space n)
    (ha : pullback k (pt V).inclusion n a = 0) : OnAxes B (n+n) (upstairs D B a) := by
  constructor
  · rw [upstairs,tower_pull D hD,pull_comp (eraseLeft B) (first B)]
    exact tower_zero _ _ _ _ (Or.inl (off_subspace (P := pt V) a ha _ (fun _ => rfl))) _
  · rw [upstairs,tower_pull D hD,pull_comp (eraseRight B) (second B)]
    exact tower_zero _ _ _ _ (Or.inr (off_subspace (P := pt V) a ha _ (fun _ => rfl))) _

lemma top_class (hn : 0 < n) (a b : Cy X n) (c : Cy X (n+n))
    (hc : cocycleValue k X (n+n) c = cup k X n n
      (normalizedValue (cocycleValue k X n a)) (normalizedValue (cocycleValue k X n b))) :
    πc X (n+n) c = (μ.ring X).product n n (πc X n a) (πc X n b) := by
  obtain ⟨u,hu,eu⟩ := normalized_class hn a
  obtain ⟨v,hv,ev⟩ := normalized_class hn b
  obtain ⟨d,hd,ed⟩ := (μ.ring X).represents n n u v
  rw [hu,hv] at hd
  have eq := P202.CupProduct.cocycleValue_injective k X (n+n) (hc.trans hd.symm)
  rw [eq,← eu,← ev]
  exact ed.symm

lemma restriction_top (hD : Coherent D) (hw : IsAlexanderWhitney (D 0))
    (hn : 0 < n) (a : Cy V.space n) (c : Cy (borel (cartesian B)).space (n+n))
    (hc : pullback k (proj (cartesian B)).map (n+n) (cocycleValue k _ (n+n) c) =
      upstairs D B (cocycleValue k _ n a)) (e : E)
    (he : pullback k (inc (cartesian B) e).map 0 (pullback k (param B) 0 sheetCochain) = 0) :
    hPullback k (fiber (cartesian B) e).map _ (πc (borel (cartesian B)).space (n+n) c) =
      (μ.ring (kFat V V).space).product n n
        (hPullback k ((forgetK V V).map ≫ fstMap V.space V.space) n (πc V.space n a))
        (hPullback k ((forgetK V V).map ≫ sndMap V.space V.space) n (πc V.space n a)) := by
  let j := (inc (cartesian B) e).map
  let p := (proj (cartesian B)).map
  let l := j ≫ first B
  let r := j ≫ second B
  refine (hPullback_homologyπ k (j ≫ p) (n+n) c).trans ?_
  refine (top_class hn (pc l n a) (pc r n a) _ ?_).trans ?_
  · unfold pc l r
    erw [cocycleValue_pullback,cocycleValue_pullback,cocycleValue_pullback,← pull_comp,hc,
      upstairs,tower_pull D hD,he,tower_top D hw,pull_comp,pull_comp]
  · exact congrArg₂ (fun u v => (μ.ring (kFat V V).space).product n n u v)
      (hPullback_homologyπ k l n a).symm (hPullback_homologyπ k r n a).symm

lemma lifted_axes (q : borel (cartesian B) ⟶ borel B.data)
    (hq : (proj (cartesian B)).map ≫ q.map = forgetProduct B ≫ (proj B.data).map)
    (a : Cochain k (borel B.data).space n)
    (ha : pullback k (borel B.data).inclusion n a = 0) :
    OnAxes B n (pullback k (proj (cartesian B)).map n (pullback k q.map n a)) := by
  rw [pull_comp,hq]
  constructor
  · rw [pull_comp]
    apply off_subspace (P := borel B.data) _ ha
    intro t
    apply (proj B.data).mapsTo
    exact (collapse V V).mapsTo (show (V.point,t.2.2) ∈ (kFat V V).subspace from Or.inl rfl)
  · rw [pull_comp]
    apply off_subspace (P := borel B.data) _ ha
    intro t
    apply (proj B.data).mapsTo
    exact (collapse V V).mapsTo (show (t.2.1,V.point) ∈ (kFat V V).subspace from Or.inr rfl)

lemma compare_fiber (hD : Coherent D) (hw : IsAlexanderWhitney (D 0))
    (hn : 0 < n) (r : Nonempty (Retraction V)) (a : Cy V.space n)
    (c : Cy (borel (cartesian B)).space (n+n))
    (hc : pullback k (proj (cartesian B)).map (n+n) (cocycleValue k _ (n+n) c) =
      upstairs D B (cocycleValue k _ n a))
    (q : borel (cartesian B) ⟶ borel B.data)
    (hq : (proj (cartesian B)).map ≫ q.map = forgetProduct B ≫ (proj B.data).map)
    (x : Class V n) (hx : πc V.space n a = forget (pt V) n x)
    (b : H (borel B.data) (n+n)) (hb : Lifts B n x b) :
    hPullback k (proj (cartesian B)).map (n+n) (πc (borel (cartesian B)).space (n+n) c) =
      hPullback k (proj (cartesian B)).map (n+n)
        (hPullback k q.map (n+n) (forget (borel B.data) (n+n) b)) := by
  obtain ⟨e,he⟩ := zero_sheet B
  obtain ⟨hh⟩ := PowerLift.retract (cartesian B) e
  apply abs_retract hh (n+n)
  rw [← abs_comp,← abs_comp (proj (cartesian B)).map,hq,← abs_comp,← Category.assoc]
  have eq : (inc (cartesian B) e).map ≫ forgetProduct B =
      (collapse V V).map ≫ (inc B.data e).map := TopCat.ext fun _ => rfl
  rw [eq,Category.assoc]
  have t := restriction_top D B hD hw hn a c hc e he
  rw [hx] at t
  have u := cartesian_product r (hb e)
  have v := congrArg (hPullback k (collapse V V).map (n+n))
    (forget_natural (n := n+n) (fiber B.data e) b)
  exact ((t.trans u.symm).trans v).trans
    (abs_comp (collapse V V).map (fiber B.data e).map (forget (borel B.data) (n+n) b)).symm

lemma identity_aux [UCompactlyGeneratedSpace.{0} V] (hD : Coherent D)
    (hw : IsAlexanderWhitney (D 0)) (hn : 0 < n) (bottom : FirstDegree V n)
    (ret : Nonempty (Retraction V)) (x : Class V n)
    (b : H (borel B.data) (n+n)) (hb : Lifts B n x b)
    (q : borel (cartesian B) ⟶ borel B.data)
    (hq : (proj (cartesian B)).map ≫ q.map = forgetProduct B ≫ (proj B.data).map) :
    ∃ (a : Cy V.space n) (c : Cy (borel (cartesian B)).space (n+n)),
      πc V.space n a = forget (pt V) n x ∧
      πc (borel (cartesian B)).space (n+n) c =
        hPullback k q.map (n+n) (forget (borel B.data) (n+n) b) ∧
      pullback k (proj (cartesian B)).map (n+n) (cocycleValue k _ (n+n) c) =
        upstairs D B (cocycleValue k V.space n a) := by
  obtain ⟨a,hx,ha⟩ := relative_rep (pt V) x
  obtain ⟨v,hv,hd⟩ := relative_rep (borel B.data) b
  obtain ⟨w,⟨dw,hw'⟩,_⟩ := cartesian_power D hD B hn (cocycleValue k V.space n a)
    (P202.CupProduct.cocycleValue_delta k V.space n a)
  let C := borel (cartesian B)
  let c : Cy C.space (n+n) := cycleOfCochain k C.space (n+n) w dw
  have hc : cocycleValue k C.space (n+n) c = w :=
    P202.CupProduct.cocycleValue_cycleOfCochain k _ _ _ _
  have he : pullback k (proj (cartesian B)).map (n+n) (cocycleValue k C.space (n+n) c) =
      upstairs D B (cocycleValue k V.space n a) := by rw [hc,hw']
  refine ⟨a,c,hx,?_,he⟩
  let d := pc q.map (n+n) v
  have ed : πc C.space (n+n) d = hPullback k q.map (n+n) (forget (borel B.data) (n+n) b) :=
    (hPullback_homologyπ k q.map (n+n) v).symm.trans (congrArg _ hv)
  rw [← ed,← sub_eq_zero,← map_sub]
  apply detect_axes B (axis_low B bottom ret)
  · have h1 := tower_axes D B hD (cocycleValue k V.space n a) ha
    have h2 := lifted_axes B q hq (cocycleValue k (borel B.data).space (n+n) v) hd
    have ec : cocycleValue k C.space (n+n) d =
        pullback k q.map (n+n) (cocycleValue k (borel B.data).space (n+n) v) :=
      cocycleValue_pullback k q.map (n+n) v
    rw [P202.CupProduct.cocycleValue_sub k C.space (n+n) c d,ec,map_sub,he]
    exact ⟨(map_sub _ _ _).trans ((congrArg₂ (· - ·) h1.1 h2.1).trans (sub_zero _)),
      (map_sub _ _ _).trans ((congrArg₂ (· - ·) h1.2 h2.2).trans (sub_zero _))⟩
  · rw [map_sub,map_sub,ed,sub_eq_zero]
    exact compare_fiber D B hD hw hn ret a c he q hq x hx b hb

lemma universal_identity (ι : Family) (M : Change) (hD : Coherent D)
    (hw : IsAlexanderWhitney (D 0)) : CartesianIdentity D ι M := by
  intro n hn B b hb q hq
  let V := K n
  obtain ⟨W⟩ := EMLetters.cells k n
  obtain ⟨t,⟨ht,_⟩,_⟩ := cwComparison V W
  let : UCompactlyGeneratedSpace.{0} V :=
    (basedCW_isCGWH (BasedCW.mk V W.val.hausdorff t ht)).1
  exact identity_aux D B hD hw hn (K_first n) (K_ret n) _ b hb q hq

theorem comparison : UniversalSquaresSpec.comparison :=
  comparison_reduction universal_identity

end FiberCalculation
end IndexGeometry.TOP05.UniversalSquares

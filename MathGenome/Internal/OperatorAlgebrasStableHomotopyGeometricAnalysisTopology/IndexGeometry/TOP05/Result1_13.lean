import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_13
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Bockstein
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Counit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_12
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open P202Specs.ChainLES P202Specs.RelativeSingularChains P202Specs.SingularChains
open scoped TensorProduct
namespace IndexGeometry.TOP05.FirstSquare
open PowerLiftSpec (k)
open OrdinarySpec SmashSpec BocksteinSpec Bockstein
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

universe u v t w
theorem general : FirstSquareSpec.general.{u,v,t,w} :=
  ⟨Bockstein.connecting, Bockstein.stability⟩

def inc4 : k →ₗ[ℤ] ZMod 4 :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun a : k => (2 : ZMod 4) * a.val
    map_zero' := by decide
    map_add' := by decide }

def proj4 : ZMod 4 →ₗ[ℤ] k :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun a : ZMod 4 => (a.val : k)
    map_zero' := by decide
    map_add' := by decide }

def seq4 : Sequence k (ZMod 4) k where
  inc := inc4
  proj := proj4
  inj := by unfold Function.Injective; decide
  surj := by unfold Function.Surjective; decide
  exactness := by
    ext x
    change (∃ y, inc4 y = x) ↔ proj4 x = 0
    revert x
    decide

def beta (n : ℕ) (X : BasedSpace.{0}) : Op (red X) k k n ((n+1 : ℕ) : ℤ) :=
  (Bockstein.relative seq4 (by simp) (pt X)).choose

lemma formula (n : ℕ) (X : BasedSpace.{0}) : Formula seq4 _ _ _ (beta n X) :=
  (Bockstein.relative seq4 (by simp) (pt X)).choose_spec.1

lemma boundary_of_lift (D : ShortComplex (CochainComplex (ModuleCat.{0} ℤ) ℤ))
    (h : DegreewiseShortExact D) (i j : ℤ) (e : (ComplexShape.up ℤ).Rel i j)
    (x : D.X₃.cycles i) (y : D.X₁.cycles j) (t : D.X₂.X i)
    (ht : D.g.f i t = D.X₃.iCycles i x)
    (hd : D.X₂.d i j t = D.f.f j (D.X₁.iCycles j y)) :
    P202Specs.ChainLES.connecting h i j e (D.X₃.homologyπ i x) = D.X₁.homologyπ j y := by
  let l := (ComplexShape.up ℤ).next j
  have hz : D.X₃.d i j (D.X₃.iCycles i x) = 0 :=
    congrArg (fun f => f x) (D.X₃.iCycles_d i j)
  have hw : D.X₁.d j l (D.X₁.iCycles j y) = 0 :=
    congrArg (fun f => f y) (D.X₁.iCycles_d j l)
  have a := P202.ChainLES.lift_formula D h i j e _ hz t ht _ hd.symm hw
  have ex : D.X₃.cyclesMk (D.X₃.iCycles i x) j ((ComplexShape.up ℤ).next_eq' e) hz = x := by
    apply (ModuleCat.mono_iff_injective (D.X₃.iCycles i)).mp inferInstance
    exact D.X₃.i_cyclesMk _ _ _ _
  have ey : D.X₁.cyclesMk (D.X₁.iCycles j y) l rfl hw = y := by
    apply (ModuleCat.mono_iff_injective (D.X₁.iCycles j)).mp inferInstance
    exact D.X₁.i_cyclesMk _ _ _ _
  rw [← ex, ← ey]
  exact a

lemma neg4 (a : k) : -seq4.inc a = seq4.inc a := by revert a; decide

/-- Lifting a cone cochain gives the two connecting maps in opposite orders.
The sign disappears on the image of the mod-two inclusion. -/
lemma commute (D : ShortComplex Ch.{0}) (h : DegreewiseShortExact (D.op.map (contra k)))
    {L : Ch.{0}} (q : D.X₃ ⟶ L)
    (i j l : ℤ) (e : i+1=j) (e' : j+1=l)
    [Projective (D.X₂.X i)] [Projective (D.X₂.X j)]
    {δ : Op D.X₁ k k i j} {ε : Op L k k j l}
    (hd : Formula seq4 _ _ _ δ) (he : Formula seq4 _ _ _ ε)
    (x : H D.X₁ k i) (y : H L k j)
    (eq : P202Specs.ChainLES.connecting h i j e x = back q k j y) :
    P202Specs.ChainLES.connecting h j l e' (δ x) = back q k l (ε y) := by
  obtain ⟨a,rfl⟩ := reps _ _ _ x
  obtain ⟨b,rfl⟩ := reps _ _ _ y
  rw [pull_cl] at eq
  obtain ⟨t,ht,ht'⟩ := EMExternal.lift_prescribed _ h i j e a (pullZ q k j b) eq
  change D.X₂.X i →ₗ[ℤ] k at t
  change t.comp (D.f.f i).hom = valZ _ _ _ a at ht
  change t.comp (D.X₂.d j i).hom =
    (valZ _ _ _ (pullZ q k j b)).comp (D.g.f j).hom at ht'
  rw [pull_val,LinearMap.comp_assoc,← ModuleCat.hom_comp] at ht'
  obtain ⟨u,hu⟩ := Module.projective_lifting_property seq4.proj t seq4.surj
  obtain ⟨v,hv⟩ := (he b).1
  obtain ⟨c,⟨hc,hc'⟩,_⟩ := (he b).2 v hv
  let f := D.g ≫ q
  obtain ⟨w,hw⟩ := Bockstein.factor (K := D.X₂) (i := j) seq4
    (u.comp (D.X₂.d j i).hom - v.comp (f.f j).hom) (by
      rw [LinearMap.comp_sub,← LinearMap.comp_assoc,← LinearMap.comp_assoc,hu,hv,ht']
      exact sub_self _)
  obtain ⟨r,⟨hr,hr'⟩,_⟩ := (hd a).2 (u.comp (D.f.f i).hom)
    (by rw [← LinearMap.comp_assoc,hu,ht])
  rw [hr',hc',pull_cl]
  apply boundary_of_lift _ h j l e' r (pullZ q k l c) w
  · change w.comp (D.f.f j).hom = valZ _ _ _ r
    apply LinearMap.ext
    intro z
    apply seq4.inj
    change ((seq4.inc.comp w).comp (D.f.f j).hom) z = (seq4.inc.comp (valZ _ _ _ r)) z
    have zero : D.f ≫ f = 0 := by simp [f,← Category.assoc]
    rw [hw,hr,LinearMap.sub_comp,LinearMap.comp_assoc,LinearMap.comp_assoc,
      LinearMap.comp_assoc,← ModuleCat.hom_comp,← ModuleCat.hom_comp,← ModuleCat.hom_comp,
      ← HomologicalComplex.comp_f,zero,HomologicalComplex.zero_f,
      ModuleCat.hom_zero,LinearMap.comp_zero,sub_zero,D.f.comm]
  · change w.comp (D.X₂.d l j).hom =
      (valZ _ _ _ (pullZ q k l c)).comp (D.g.f l).hom
    rw [pull_val,LinearMap.comp_assoc,← ModuleCat.hom_comp]
    change _ = (valZ _ _ _ c).comp (f.f l).hom
    apply LinearMap.ext
    intro z
    apply seq4.inj
    change ((seq4.inc.comp w).comp (D.X₂.d l j).hom) z =
      ((seq4.inc.comp (valZ _ _ _ c)).comp (f.f l).hom) z
    rw [hw,hc,LinearMap.sub_comp,Bockstein.square,zero_sub,LinearMap.comp_assoc,
      LinearMap.comp_assoc,← ModuleCat.hom_comp,← ModuleCat.hom_comp,← f.comm,ModuleCat.hom_comp,← LinearMap.comp_assoc,← hc,
      LinearMap.neg_apply]
    exact neg4 (valZ L k l c (f.f l z))


open EMRepresentSpec (Suspended pullH)
open CupSquaresSpec (localRed project)
open JointGeometry.SpaceCofibers.Specs (pullback)
variable {X Y : BasedSpace.{0}} {n : ℕ}

lemma suspended_eq (p : BasedMap (mappingCone (.id X)) (suspension X))
    (q : (coneSeq (.id X)).X₃ ⟶ red (suspension X))
    (h : DegreewiseShortExact ((coneSeq (.id X)).op.map (contra k)))
    (hp : CofiberSpec.Boundary (.id X) p) (hq : (coneSeq (.id X)).g ≫ q = push p)
    {x : R X k n} {y : R (suspension X) k (n+1)} (hs : Suspended x y) :
    P202Specs.ChainLES.connecting h (n : ℤ) (n.succ : ℤ) (by simp) x = back q k n.succ y := by
  obtain ⟨p',q',h',hp',hq',_,_,e⟩ := hs
  have ep : p = p' := by
    apply BasedMap.ext
    intro a
    exact Cofiber.coneInd (.id X) (P := fun w => p w = p' w)
      (fun b => (hp.1 b).trans (hp'.1 b).symm)
      (fun t b => (hp.2 t b).trans (hp'.2 t b).symm) a
  subst p'
  have eq : q = q' := (cancel_epi (coneSeq (.id X)).g).mp (hq.trans hq'.symm)
  subst q'
  exact e

lemma beta_stable : CounitSpec.Stable (A := k) (fun n X x => beta n X x) := by
  constructor
  · intro n X Y _ _ f x
    exact (Bockstein.natural (push f) (formula n X) (formula n Y) x).symm
  intro n X hx x y hs
  obtain ⟨e,he⟩ := EMNormalization.susp_exists hx k (n+1)
  obtain ⟨p,q,h,hp,hq,hi,hj,_⟩ := he (beta n X x)
  refine ⟨p,q,h,hp,hq,hi,hj,?_⟩
  let inst (i : ℤ) : Projective ((coneSeq (.id X)).X₂.X i) := P202.RelativeCupProduct.ordinary_relative_projective ℤ
    (pt (mappingCone (.id X))) i
  exact commute (coneSeq (.id X)) h q n n.succ n.succ.succ (by simp) (by simp)
    (formula n X) (formula (n+1) _) x y (suspended_eq p q h hp hq hs)


variable (S : SteenrodSpec.Squares)

def sq : CounitSpec.Operation k := fun n X x =>
  ((S.M.rel (pt X)).coh ((n+1 : ℕ) : ℤ)).symm
    (S.relative (pt X) n 1 ((S.M.rel (pt X)).coh n x))

lemma sq_val (x : R X k n) :
    (S.M.rel (pt X)).coh ((n+1 : ℕ) : ℤ) (sq S n X x) =
      S.relative (pt X) n 1 ((S.M.rel (pt X)).coh n x) :=
  AddEquiv.apply_symm_apply _ _

lemma sq_nat (f : BasedMap X Y) (x : R Y k n) :
    pullH f k (n+1) (sq S n Y x) = sq S n X (pullH f k n x) := by
  apply ((S.M.rel (pt X)).coh ((n+1 : ℕ) : ℤ)).injective
  rw [sq_val]
  have nat (i : ℕ) (z : R Y k i) :
      (S.M.rel (pt X)).coh i (pullH f k i z) =
      (JointGeometry.Homology.Specs.relativeCohomologyFunctor k i).map (pointed f).op
        ((S.M.rel (pt Y)).coh i z) := (S.M.pair (pointed f) i).2.2 z
  rw [nat,nat,sq_val,S.laws.relative_natural]

lemma loc_inj (X : BasedSpace.{0}) (n : ℕ) :
    Function.Injective (localRed S.M X n) := by
  have := S.consistent.1 X n
  exact ((ModuleCat.mono_iff_injective (project X n)).mp inferInstance).comp
    ((S.M.rel (pt X)).coh n).injective

lemma loc_sq (x : R X k n) :
    localRed S.M X ((n+1 : ℕ) : ℤ) (sq S n X x) =
      S.reduced X.space n 1 (localRed S.M X n x) := by
  change project X _ ((S.M.rel (pt X)).coh _ (sq S n X x)) = _
  rw [sq_val]
  exact (S.consistent.2.2.2.2 X n 1 _).symm

lemma reflection_inj (r : BasedMap (suspension X) (suspension X))
    (hr : ∀ t x, r (suspMk X t x) = suspMk X (unitInterval.symm t) x) (j : ℤ) :
    Function.Injective (pullback k j r) := by
  let f : (suspension X).space ⟶ (suspension X).space := TopCat.ofHom r.hom
  have h : f ≫ f = 𝟙 _ := by
    ext a
    change r (r a) = a
    refine Quot.inductionOn a ?_
    rintro ⟨t,x⟩
    change r (r (suspMk X t x)) = _
    rw [hr,hr,unitInterval.symm_symm]
    rfl
  let F := JointGeometry.Homology.Specs.reducedCohomologyFunctor k j
  have hi : pullback k j r ≫ pullback k j r = 𝟙 _ := by
    change F.map f.op ≫ F.map f.op = _
    rw [← F.map_comp,← op_comp,h,op_id,F.map_id]
  intro a b hab
  have e (z) : pullback k j r (pullback k j r z) = z :=
    congrArg (fun m => m z) hi
  exact (e a).symm.trans ((congrArg (pullback k j r) hab).trans (e b))

lemma sq_stable : CounitSpec.Stable (sq S) := by
  refine ⟨fun _ _ _ _ _ f x => sq_nat S f x,?_⟩
  intro n X hx x y hs
  obtain ⟨p,q,h,r,e,hp,hq,hr,cal,comm⟩ := S.cone X hx
  obtain ⟨d,hd⟩ := EMNormalization.susp_exists hx k (n+1)
  have ht := hd (sq S n X x)
  suffices d (sq S n X x) = sq S (n+1) (suspension X) y by rwa [← this]
  apply loc_inj S _ (n+2)
  apply reflection_inj r hr
  have a := (cal n).2.2 x y (suspended_eq p q h hp hq hs)
  have b := (cal ((n+1 : ℕ) : ℤ)).2.2 _ _ (suspended_eq p q h hp hq ht)
  refine b.symm.trans ?_
  rw [loc_sq,loc_sq]
  have c := comm n 1 (localRed S.M X n x)
  rw [a] at c
  exact c.symm.trans (S.laws.reduced_natural (TopCat.ofHom r.hom) (n+1) 1 _)


open ProductSpec P202Specs.AlexanderWhitney
open P202Specs.RelativeCupProduct (relativeCocycleValue)
open P202Specs.CohomologyPairs (relativeCochains)
open private relativeCocycleValue_injective from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan
open JointGeometry.Cartan

lemma value (P : Pair.{0}) (n : ℕ) (a : (RC P k).cycles (n : ℤ)) :
    ∃ b : (relativeCochains k k P).cycles (n : ℤ),
      (S.M.rel P).coh n (rClass P k n a) = (relativeCochains k k P).homologyπ (n : ℤ) b ∧
      ∀ s : Simplex P.space n, relativeCocycleValue k P n b (Finsupp.single s 1) =
        rVal P k n a (Finsupp.single s 1) := by
  obtain ⟨b,hb,hc⟩ := (S.M.rel P).cocycles n a
  refine ⟨b,hc,fun s => ?_⟩
  let z := (ordinaryNonnegativeIso ℤ ℤ P.space n).inv (Finsupp.single s 1)
  have h := (S.M.rel P).pure n ((RC P k).iCycles (n : ℤ) a)
    ((projection sing P).f (n : ℤ) z) 1
  have e := (S.M.quotient P n).1 (z ⊗ₜ[ℤ] (1 : k))
  change (S.M.rel P).chain n (((projection sing P).f (n : ℤ)).hom.rTensor k
    (z ⊗ₜ[ℤ] (1 : k))) = _ at e
  rw [LinearMap.rTensor_tmul] at e
  dsimp only [z] at e
  rw [S.M.generator] at e
  rw [mul_one,← hb,e] at h
  exact h

def lift01 {V : TopCat.{0}} (a : Co V 1 k) : Co V 1 (ZMod 4) :=
  (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ V 1)).constr ℤ
    (fun s => ((a (Finsupp.single s 1)).val : ZMod 4))

lemma lift_single {V : TopCat.{0}} (a : Co V 1 k) (s : Simplex V 1) :
    lift01 a (Finsupp.single s 1) = ((a (Finsupp.single s 1)).val : ZMod 4) :=
  (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ V 1)).constr_basis ℤ
    (fun t => ((a (Finsupp.single t 1)).val : ZMod 4)) s

lemma lift_relative (P : Pair.{0}) (a : (RC P k).cycles (1 : ℤ)) :
    ∃ l : (Chains.integralChains P).X 1 →ₗ[ℤ] ZMod 4,
      seq4.proj.comp l = valZ _ k 1 a ∧ l.comp (relCoord P 1) = lift01 (rVal P k 1 a) := by
  let v := rVal P k 1 a
  let b := lift01 v
  have hb : ProductSpec.pull P.inclusion b = 0 := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ P.sub 1)).ext
    intro s
    have h := DFunLike.congr_fun (RelativeLaws.vanishing (n := 1) P a) (Finsupp.single s 1)
    change v (((chainMap ℤ ℤ P.inclusion).f 1).hom (Finsupp.single s 1)) = 0 at h
    rw [P202.SingularChains.chainMap_single] at h
    rw [Finsupp.coe_basisSingleOne]
    change lift01 v (((chainMap ℤ ℤ P.inclusion).f 1).hom (Finsupp.single s 1)) = 0
    rw [P202.SingularChains.chainMap_single,lift_single,h]
    rfl
  obtain ⟨hs,hx⟩ := RelativeLaws.coordinates P 1
  have hker : (relCoord P 1).ker ≤ b.ker := by
    intro x h
    obtain ⟨y,rfl⟩ := (hx x).mp h
    exact DFunLike.congr_fun hb y
  let l := (relCoord P 1).liftOfSurjective hs ⟨b,hker⟩
  have hl : l.comp (relCoord P 1) = b :=
    LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hs hker
  refine ⟨l,?_,hl⟩
  have eq : seq4.proj.comp b = v := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ P.space 1)).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,LinearMap.comp_apply]
    unfold b
    rw [lift_single]
    exact (show ∀ x : k, seq4.proj (x.val : ZMod 4) = x by decide) _
  apply LinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := hs z
  exact DFunLike.congr_fun ((congrArg (fun m => seq4.proj.comp m) hl).trans eq) y


/-- The coboundary of the zero-one lift counts the carry on the two consecutive edges. -/
lemma triangle {V : TopCat.{0}} (a : Co V 1 k) (ha : ProductSpec.d a = 0)
    (s : Simplex V 2) :
    lift01 a (boundary ℤ ℤ V 1 (Finsupp.single s 1)) =
    seq4.inc (a (Finsupp.single (interval s 0 1 (by decide)) 1) *
      a (Finsupp.single (interval s 1 1 (by decide)) 1)) := by
  have e : intervalInclusion 0 1 2 (by decide) = SimplexCategory.δ 2 := by
    ext i
    fin_cases i <;> rfl
  have f : intervalInclusion 1 1 2 (by decide) = SimplexCategory.δ 0 := by
    ext i
    fin_cases i <;> rfl
  have h := DFunLike.congr_fun ha (Finsupp.single s 1)
  change a (boundary ℤ ℤ V 1 (Finsupp.single s 1)) = 0 at h
  have front : interval s 0 1 (by decide) = face 2 s := by unfold interval; rw [e]; rfl
  have rear : interval s 1 1 (by decide) = face 0 s := by unfold interval; rw [f]; rfl
  rw [front,rear]
  rw [P202.SingularChains.boundary_single,Fin.sum_univ_three] at h ⊢
  simp only [Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,
    pow_zero,pow_one,neg_one_sq,one_smul,neg_smul,map_add,map_neg,lift_single] at h ⊢
  exact (show ∀ x y z : k, x + -y + z = 0 →
    (x.val : ZMod 4) + -(y.val : ZMod 4) + z.val = seq4.inc (z*x) by decide) _ _ _ h

lemma degree_one (X : BasedSpace.{0}) (x : R X k 1) : beta 1 X x = sq S 1 X x := by
  let P := pt X
  obtain ⟨a,rfl⟩ := Bockstein.reps (red X) k 1 x
  obtain ⟨l,hl,hl'⟩ := lift_relative P a
  obtain ⟨b,⟨hb,hb'⟩,_⟩ := (formula 1 X a).2 l hl
  obtain ⟨a',ha',va⟩ := value S P 1 a
  obtain ⟨b',hc,vb⟩ := value S P 2 b
  obtain ⟨c,hc',hclass⟩ := S.laws.relative_top P 1 a'
  have eq : b' = c := by
    apply relativeCocycleValue_injective P (P202.CohomologyPairs.short_exact k k P) 2
    rw [hc']
    apply (Finsupp.basisSingleOne : Module.Basis _ k (Chains k P.space 2)).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,vb,P202.CupProduct.cup_single,one_mul,va,va]
    apply seq4.inj
    refine (DFunLike.congr_fun hb (relCoord P 2 (Finsupp.single s 1))).trans ?_
    change l ((Chains.integralChains P).d ((1+1 : ℕ) : ℤ) 1
      (relCoord P (1+1) (Finsupp.single s 1))) = _
    erw [RelativeLaws.coordinate_d P 1]
    exact (DFunLike.congr_fun hl' _).trans
      (triangle _ (RelativeLaws.closed (n := 1) P a) s)
  apply ((S.M.rel (pt X)).coh ((1+1 : ℕ) : ℤ)).injective
  rw [sq_val]
  exact (congrArg ((S.M.rel P).coh 2) hb').trans (hc.trans
    ((congrArg ((relativeCochains k k P).homologyπ 2) eq).trans
      (hclass.symm.trans (congrArg (S.relative P 1 1) ha'.symm))))


open private viaRel_map viaRel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CupSquares
open CupSquares
open private reducedPairProjection_natural from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
open JointGeometry.SpaceCofibers
open JointGeometry.SpaceCofibers.Specs.Foundations

lemma loc_nat (f : BasedMap X Y) (x : R Y k n) :
    localRed S.M X n (pullH f k n x) = pullback k n f (localRed S.M Y n x) := by
  have a := viaRel_map S.M (pointed f) n x
  have b := reducedPairProjection_natural k (pointed f) n
  exact (congrArg (JointGeometry.SpaceCofibers.Specs.Foundations.reducedPairProjection k (pt X) n) a).trans
    (congrArg (fun m => m (viaRel S.M (pt Y) n x)) b.symm)

open private singularCounitMap singularVertex counitPullbackInjective from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
open JointGeometry.EMSpaces

include S in
/-- Positive output degree lets us detect equality on the singular realization. -/
lemma detection (X : BasedSpace.{0}) (n : ℕ) :
    ∃ (Y : BasedSpace.{0}) (f : BasedMap Y X), Nonempty (Spaces.basedCells Y) ∧
      Function.Injective (pullH f k (n+1)) := by
  let W := basedRealization (singularVertex X)
  let f : BasedMap W.toBasedSpace X := singularCounitMap X
  have : T2Space W.toBasedSpace := W.hausdorff
  refine ⟨W.toBasedSpace,f,EMLetters.cells_of_vertex _ ⟨W.cells,W.pointCell⟩,?_⟩
  intro x y h
  apply loc_inj S X (n+1)
  apply counitPullbackInjective X n
  exact (loc_nat S f x).symm.trans ((congrArg (localRed S.M _ _) h).trans (loc_nat S f y))

theorem comparison (n : ℕ) (X : BasedSpace.{0}) (x : R X k n) :
    beta n X x = sq S n X x := by
  obtain ⟨ι,_,hr,_,hs,_⟩ := EMRepresent.classification.{0}
  obtain ⟨Y,f,hy,hf⟩ := detection S X n
  apply hf
  refine (Bockstein.natural (push f) (formula n Y) (formula n X) x).symm.trans ?_
  exact (Counit.detection k ι hr hs (fun m Z z => beta m Z z) (sq S)
    beta_stable (sq_stable S) (degree_one S _ _) n Y hy (pullH f k n x)).trans
      (sq_nat S f x).symm

theorem modFour : FirstSquareSpec.modFour := by
  refine ⟨seq4,fun _ => rfl,fun _ => rfl,beta,formula,beta_stable,?_⟩
  intro S n X x
  rw [comparison S n X x]
  exact sq_val S x

end IndexGeometry.TOP05.FirstSquare


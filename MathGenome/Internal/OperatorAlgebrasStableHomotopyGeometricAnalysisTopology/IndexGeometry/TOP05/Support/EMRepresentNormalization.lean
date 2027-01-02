import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresentNormalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentLetters
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.HurewiczOne
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsRelativeLaws
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Linearize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex JointGeometry.Spectra.Specs
open P202Specs.ChainLES
namespace IndexGeometry.TOP05.EMNormalization
open EMRepresentSpec OrdinarySpec SmashSpec ProductSpec
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {A : Type u} [AddCommGroup A] {X Y Z : BasedSpace.{u}} {n : ℕ}

lemma pull_comp (f : BasedMap X Y) (g : BasedMap Y Z) (x : H Z A n) :
    pullH (g.comp f) A n x = pullH f A n (pullH g A n x) := by
  change homologyMap ((contra A).map (push (g.comp f)).op) (n : ℤ) x =
    (homologyMap ((contra A).map (push g).op) (n : ℤ) ≫
      homologyMap ((contra A).map (push f).op) (n : ℤ)) x
  rw [← Ordinary.push_comp, op_comp, Functor.map_comp, homologyMap_comp]
lemma suspended_unique {x : H X A n} {y z : H (suspension X) A (n+1)}
    (h : Suspended x y) (h' : Suspended x z) : y = z := by
  obtain ⟨p,q,k,hp,hq,_,hi,e⟩ := h
  obtain ⟨p',q',k',hp',hq',_,_,e'⟩ := h'
  have ep : p = p' := by
    apply BasedMap.ext
    intro a
    exact Cofiber.coneInd (.id X) (P := fun w => p w = p' w)
      (fun b => (hp.1 b).trans (hp'.1 b).symm)
      (fun t b => (hp.2 t b).trans (hp'.2 t b).symm) a
  subst p'
  have eq : q = q' := (cancel_epi (coneSeq (.id X)).g).mp (hq.trans hq'.symm)
  subst q'
  exact (ModuleCat.mono_iff_injective _).mp (inferInstanceAs
    (Mono (homologyMap ((contra A).map q.op) (n.succ : ℤ)))) (e.symm.trans e')

lemma suspended_pull {x : H Y A n} {y : H (suspension Y) A (n+1)}
    (h : Suspended x y) (f : BasedMap X Y) (hx : Nonempty (Spaces.basedCells X)) :
    Suspended (pullH f A n x) (pullH (suspMap f) A (n+1) y) := by
  obtain ⟨p,q,k,hp,hq,_,_,e⟩ := h
  obtain ⟨r,s,hr,hs,hiso⟩ := Ordinary.cones.{u,u} (.id X) hx hx
  obtain ⟨_,l,hl⟩ := Ordinary.suspensionIso X hx A
  have hqiso := (hiso A).2.2
  refine ⟨r,s,l,hr,hs,(hl (n : ℤ)).2,?_,?_⟩
  · exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((quasiIso_iff _).mp hqiso (n.succ : ℤ))
  obtain ⟨_,φ,_,_,hb,_,hc⟩ := Ordinary.coneMaps (.id X) (.id Y) f f (fun _ => rfl)
  have sq := hc r p s q hr hp hs hq
  let ψ := (contra A).mapShortComplex.map (ShortComplex.opMap φ)
  have hn := HomologySequence.δ_naturality ψ
    (shortExact_of_degreewise_shortExact _ k) (shortExact_of_degreewise_shortExact _ l)
    (n : ℤ) (n.succ : ℤ) (by simp)
  change connecting k _ _ _ ≫ homologyMap ((contra A).map φ.τ₃.op) _ =
    homologyMap ((contra A).map φ.τ₁.op) _ ≫ connecting l _ _ _ at hn
  rw [hb] at hn
  have m := congrArg (fun t => t x) hn.symm
  refine m.trans ?_
  change homologyMap ((contra A).map φ.τ₃.op) _ (connecting k _ _ _ x) = _
  rw [e]
  change (homologyMap ((contra A).map q.op) (n.succ : ℤ) ≫
    homologyMap ((contra A).map φ.τ₃.op) _) y =
    (homologyMap ((contra A).map (push (suspMap f)).op) (n.succ : ℤ) ≫
      homologyMap ((contra A).map s.op) _) y
  rw [← homologyMap_comp, ← homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, sq]

open P202Specs.SingularChains P202Specs.HurewiczOne P202.HurewiczOne
open P202Specs.RelativeSingularChains (Pair projection)
open P202.RelativeCupProduct (cycleOfElement iCycles_cycleOfElement)
open RelativeLaws
abbrev ZeroCycles (X : BasedSpace.{u}) (A : Type u) [AddCommGroup A] :=
  (RC (pt X) A).cycles ((0 : ℕ) : ℤ)

def value (a : ZeroCycles X A) (x : X) : A :=
  rVal (pt X) A 0 a (Finsupp.single (pointSimplex (X := X.space) x) 1)
lemma point_pull {U V : TopCat.{u}} (f : U ⟶ V) (a : Co V 0 A) (x : U) :
    pull f a (Finsupp.single (pointSimplex x) 1) =
      a (Finsupp.single (pointSimplex (f x)) 1) := by
  rw [pull_single]
  congr 2

lemma zero_ext {U : TopCat.{u}} {a b : Co U 0 A}
    (h : ∀ x : U, a (Finsupp.single (pointSimplex x) 1) =
      b (Finsupp.single (pointSimplex x) 1)) : a = b := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ U 0)).ext
  intro s
  have e : pointSimplex ((simplexEquiv U 0 s) (.single 0)) = s := by
    apply (simplexEquiv U 0).injective
    rw [simplexEquiv_point]
    ext t
    exact congrArg (simplexEquiv U 0 s) (Subsingleton.elim _ _)
  simpa only [e,Finsupp.coe_basisSingleOne] using h (simplexEquiv U 0 s (.single 0))

lemma value_injective : Function.Injective (value (X := X) (A := A)) := by
  intro a b h
  have e : rVal (pt X) A 0 a = rVal (pt X) A 0 b := zero_ext (congrFun h)
  apply (ModuleCat.mono_iff_injective ((RC (pt X) A).iCycles ((0 : ℕ) : ℤ))).mp inferInstance
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (coordinates (pt X) 0).1 x
  exact DFunLike.congr_fun e z

lemma value_pull (f : BasedMap X Y) (c : ZeroCycles Y A) (x : X) :
    value (X := X) (A := A) (cyclesMap (relPull (pointed f) A) ((0 : ℕ) : ℤ) c) x =
    value c (f x) := by
  unfold value
  rw [rVal_pull]
  exact point_pull (pointed f).map _ x

abbrev seed (A : Type u) [AddCommGroup A] := symb A 0 (ULift.up (OrthogonalSpec.unit 0))
section Coeff
open LinearizeSpec
variable {B : Type u} [AddCommGroup B] (m : A →ₗ[ℤ] B)

lemma map_symbol {U : Type u} (x y : U) (a : A) :
    Finsupp.mapRange m (map_zero m) (symbol A x y a) = symbol B x y (m a) := by
  classical
  by_cases e : y = x
  · subst y
    simp [symbol]
  · simp [symbol,e,Finsupp.singleAddHom_apply]

def coeffMap (n : ℕ) : BasedMap (K A n) (K B n) where
  hom := ⟨fun x => Finsupp.mapRange m (map_zero m)
    (show SumAt A (S n).point from x), by
    apply (Linearize.quotient A n).continuous_iff.mpr
    let w : Words A (Linearize.T n) → Words B (Linearize.T n) :=
      fun t => ⟨⟨t.1.1,m ∘ t.1.2⟩,t.2⟩
    have hw : Continuous w := by
      apply continuous_sigma
      intro s
      change Continuous (fun x : Fin s.1 → Linearize.T.{u} n =>
        (⟨⟨s.1,m ∘ s.2⟩,x⟩ : Words B (Linearize.T n)))
      exact continuous_sigmaMk (σ := fun s : Shape B => Fin s.1 → Linearize.T.{u} n)
        (i := ⟨s.1,m ∘ s.2⟩)
    convert (Linearize.quotient B n).continuous.comp hw using 1
    funext t
    change Finsupp.mapRange m (map_zero m) (evaluate A (Linearize.base n) t) =
      evaluate B (Linearize.base n) (w t)
    simp only [evaluate,Finsupp.mapRange_finsetSum,map_symbol,w,Function.comp_apply]⟩
  point_eq := Finsupp.mapRange_zero (hf := map_zero m)


def coeffCochains (X : BasedSpace.{u}) : RC (pt X) A ⟶ RC (pt X) B where
  f i := ModuleCat.ofHom (show (((red X).X i →ₗ[ℤ] A) →ₗ[ℤ] ((red X).X i →ₗ[ℤ] B)) from
    { toFun := fun g => m.comp g
      map_add' := fun f g => LinearMap.comp_add _ _ _
      map_smul' := by intro r f; ext x; exact map_smul m r (f x) })
  comm' _ _ _ := rfl

lemma coeff_val (a : (RC (pt X) A).cycles (n : ℤ)) :
    rVal (pt X) B n (cyclesMap (coeffCochains m X) (n : ℤ) a) =
      m.comp (rVal (pt X) A n a) := by
  change relVal _ _ _ ((RC (pt X) B).iCycles _ _) = _
  have h := congrArg (fun f => f a) (cyclesMap_i (coeffCochains m X) (n : ℤ))
  change (RC (pt X) B).iCycles _ (cyclesMap (coeffCochains m X) (n : ℤ) a) = _ at h
  rw [h]
  rfl

lemma coeff_natural (f : BasedMap X Y) (z : H Y A n) :
    homologyMap (coeffCochains m X) (n : ℤ) (pullH f A n z) =
      pullH f B n (homologyMap (coeffCochains m Y) (n : ℤ) z) := by
  change (homologyMap (relPull (pointed f) A) (n : ℤ) ≫
    homologyMap (coeffCochains m X) (n : ℤ)) z =
    (homologyMap (coeffCochains m Y) (n : ℤ) ≫ homologyMap (relPull (pointed f) B) (n : ℤ)) z
  rw [← homologyMap_comp,← homologyMap_comp]
  have h : relPull (pointed f) A ≫ coeffCochains m X =
      coeffCochains m Y ≫ relPull (pointed f) B := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  rw [h]
  rfl

theorem coefficients_of_universal {ι : Family.{u}}
    (h : ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] (m : A →ₗ[ℤ] B) (n : ℕ),
      homologyMap (coeffCochains m (K A n)) (n : ℤ) (ι A n) = ev ι (coeffMap m n)) :
    Coefficients ι := by
  intro A B _ _ m n
  refine ⟨coeffMap m n,fun _ => rfl,?_⟩
  intro X g a ha
  refine ⟨cyclesMap (coeffCochains m X) (n : ℤ) a, coeff_val m a, ?_⟩
  have e : homologyMap (coeffCochains m X) (n : ℤ) (rClass (pt X) A n a) =
      rClass (pt X) B n (cyclesMap (coeffCochains m X) (n : ℤ) a) :=
    congrArg (fun f => f a) (homologyπ_naturality (coeffCochains m X) (n : ℤ))
  rw [← e,ha]
  unfold ev
  rw [coeff_natural,h,pull_comp]

lemma coeff_zero (a : ZeroCycles (K A 0) A) (b : ZeroCycles (K B 0) B)
    (ha : ∀ x, value a (seed A x) = x) (hb : ∀ y, value b (seed B y) = y) :
    homologyMap (coeffCochains m (K A 0)) ((0 : ℕ) : ℤ) (rClass (SmashSpec.pt (K A 0)) A 0 a) =
      pullH (coeffMap m 0) B 0 (rClass (SmashSpec.pt (K B 0)) B 0 b) := by
  have he : homologyMap (coeffCochains m (K A 0)) ((0 : ℕ) : ℤ) (rClass (SmashSpec.pt (K A 0)) A 0 a) =
      rClass (SmashSpec.pt (K A 0)) B 0 (cyclesMap (coeffCochains m (K A 0)) ((0 : ℕ) : ℤ) a) :=
    congrArg (fun f => f a) (homologyπ_naturality (coeffCochains m (K A 0)) ((0 : ℕ) : ℤ))
  unfold pullH
  rw [he,RelativeLaws.rClass_pull]
  apply congrArg (rClass (SmashSpec.pt (K A 0)) B 0)
  apply value_injective
  funext x
  rw [value_pull]
  have hh : Function.Surjective (seed A) := (Linearize.levelZero A).2.2
  obtain ⟨v,rfl⟩ := hh x
  have hs : coeffMap m 0 (seed A v) = seed B (m v) := map_symbol m (S 0).point (ULift.up (OrthogonalSpec.unit 0)) v
  change value (X := K A 0) (A := B) (cyclesMap (coeffCochains m (K A 0)) ((0 : ℕ) : ℤ) a) (seed A v) = value b (coeffMap m 0 (seed A v))
  rw [hs,hb]
  refine Eq.trans ?_ (congrArg m (ha v))
  unfold value
  rw [coeff_val]
  rfl

end Coeff

open LinearizeSpec (S SumAt)
open EMLettersSpec
open Linearize (orientedCube sphereHomeo sphereStep sphere_cells)
open private covers cube_interior from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedSphereModel
open scoped unitInterval

lemma desc {f g : BasedMap (S (n+1)) X}
    (h : GenLoop.Homotopic (mapLoop f (orientedCube _)) (mapLoop g (orientedCube _))) :
    CofiberSpec.cls f = CofiberSpec.cls g := by
  classical
  obtain ⟨L⟩ := h
  let c := orientedCube.{u} (n+1)
  have hi := cube_interior sphereHomeo.{u} (fun j => (sphereStep j).point_eq)
    orientedCube (fun _ => rfl) (fun _ _ => rfl) (n+1)
  have hs : Function.Surjective c := by
    intro x
    by_cases hx : x = (S (n+1)).point
    · exact ⟨0,(GenLoop.boundary c 0 ⟨0,.inl rfl⟩).trans hx.symm⟩
    exact covers sphereHomeo (fun j => (sphereStep j).point_eq)
      orientedCube (fun _ => rfl) (fun _ _ => rfl) _ x hx
  choose r hr using hs
  have hb (t : I) (v) (hv : c v = (S (n+1)).point) : L (t,v) = X.point := by
    have hmem : v ∈ Cube.boundary _ := by
      by_contra e
      exact (hi v e).1 hv
    exact (L.eq_fst t hmem).trans ((congrArg f hv).trans f.point_eq)
  have he (t : I) (v) : L (t,r (c v)) = L (t,v) := by
    by_cases hv : v ∈ Cube.boundary _
    · have e := GenLoop.boundary c v hv
      exact (hb t _ ((hr _).trans e)).trans (hb t _ e).symm
    rw [← (hi v hv).2 _ (hr (c v)).symm]
  apply Quotient.sound
  change f.hom.HomotopicRel g.hom {(S (n+1)).point}
  refine ⟨{ toFun := fun p => L (p.1,r p.2)
            continuous_toFun := ?_
            map_zero_left := fun x => (L.map_zero_left _).trans (congrArg f (hr x))
            map_one_left := fun x => (L.map_one_left _).trans (congrArg g (hr x))
            prop' := ?_ }⟩
  · let q : I × (Fin (n+1) → I) → I × S.{u} (n+1) := fun p => (p.1,c p.2)
    have : T2Space (S.{u} (n+1)) := inferInstanceAs (T2Space (Linearize.T.{u} (n+1)))
    have hq : Continuous q := continuous_fst.prodMk (c.val.continuous.comp continuous_snd)
    apply (hq.isClosedMap.isQuotientMap hq (fun p => ⟨(p.1,r p.2),Prod.ext rfl (hr _)⟩)).continuous_iff.mpr
    exact L.continuous.congr fun p => (he p.1 p.2).symm
  · rintro t x (rfl : x = (S (n+1)).point)
    exact (hb t _ (hr _)).trans f.point_eq.symm

def letter (n : ℕ) (a : A) := (EMLetters.exists_letter A n a).choose
lemma letter_apply (a : A) (x : S.{u} n) : letter n a x = symb A n x a :=
  (EMLetters.exists_letter A n a).choose_spec x

lemma letter_cube (a : A) :
    mapLoop (letter n a) (orientedCube n) = Linearize.characteristic a n := by
  apply GenLoop.ext
  intro x
  exact (letter_apply a _).trans (Linearize.characteristic_apply a n x).symm

lemma letter_bij (A : Type u) [AddCommGroup A] (n : ℕ) :
    Function.Bijective (fun a : A => CofiberSpec.cls (letter n a)) := by
  have h : Function.Bijective (Linearize.fundamental (B := A) n) := by
    cases n with
    | zero => exact Linearize.seed_bijective A
    | succ k => exact (Linearize.sphere_groups A k).1
  constructor
  · intro a b e
    apply h.1
    unfold Linearize.fundamental
    rw [← letter_cube,← letter_cube]
    obtain ⟨L⟩ := (show (letter n a).hom.HomotopicRel (letter n b).hom {(S n).point}
      from Quotient.exact e)
    apply Quotient.sound
    refine ⟨⟨L.toHomotopy.compContinuousMap (orientedCube n).val,?_⟩⟩
    intro t v hv
    exact L.eq_fst t (GenLoop.boundary _ _ hv)
  · rintro ⟨f⟩
    cases n with
    | zero =>
      obtain ⟨a,ha⟩ := (Linearize.levelZero A).2.surjective (f (ULift.up (OrthogonalSpec.unit 0)))
      refine ⟨a,congrArg CofiberSpec.cls (BasedMap.ext fun x => ?_)⟩
      by_cases hx : x = (S 0).point
      · subst x
        exact (letter 0 a).point_eq.trans f.point_eq.symm
      obtain ⟨v,rfl⟩ := covers sphereHomeo (fun j => (sphereStep j).point_eq)
        orientedCube (fun _ => rfl) (fun _ _ => rfl) _ x hx
      exact (letter_apply a _).trans ha
    | succ k =>
      obtain ⟨a,ha⟩ := h.2 ⟦mapLoop f (orientedCube _)⟧
      refine ⟨a,desc ?_⟩
      rw [letter_cube]
      exact Quotient.exact ha

def raw {ι : Family.{u}} (hr : Represents ι) (A : Type u) [AddCommGroup A] (n : ℕ) :
    A ≃+ H (S n) A n :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun a : A => ev ι (letter n a)) (by
      intro a b
      obtain ⟨_,_,ha,_⟩ := hr A n _ (sphere_cells n)
      apply ha
      intro x
      exact (letter_apply _ _).trans ((map_add (symb A n x) a b).trans
        (congrArg₂ (fun u v : SumAt A (S n).point => u + v)
          (letter_apply a x).symm (letter_apply b x).symm)))) (by
    obtain ⟨e,he,_⟩ := hr A n _ (sphere_cells n)
    have eq : (fun a : A => ev ι (letter n a)) =
        e ∘ (fun a : A => CofiberSpec.cls (letter n a)) := funext fun a => (he _).symm
    change Function.Bijective (fun a : A => ev ι (letter n a))
    rw [eq]
    exact e.bijective.comp (letter_bij A n))

lemma susp_exists (hx : Nonempty (Spaces.basedCells X)) (A : Type u) [AddCommGroup A] (n : ℕ) :
    ∃ e : H X A n ≃+ H (suspension X) A (n+1), ∀ x, Suspended x (e x) := by
  obtain ⟨p,q,hp,hq,hiso⟩ := Ordinary.cones.{u,u} (.id X) hx hx
  obtain ⟨_,k,hl⟩ := Ordinary.suspensionIso X hx A
  have hqiso := (hiso A).2.2
  let d := connecting k (n : ℤ) (n.succ : ℤ) (by simp)
  let j := homologyMap ((contra A).map q.op) (n.succ : ℤ)
  have hd : IsIso d := (hl (n : ℤ)).2
  have hj : IsIso j := (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    ((quasiIso_iff _).mp hqiso (n.succ : ℤ))
  refine ⟨((asIso d ≪≫ (asIso j).symm).toLinearEquiv).toAddEquiv,
    fun x => ⟨p,q,k,hp,hq,hd,hj,?_⟩⟩
  change d x = (d ≫ inv j ≫ j) x
  rw [IsIso.inv_hom_id,Category.comp_id]
  rfl

def step (A : Type u) [AddCommGroup A] (n : ℕ) :
    H (S (n+1)) A (n+1) ≃+ H (suspension (S n)) A (n+1) := by
  have : IsIso (push (sphereStep.{u} n)) := Linearize.step_iso n
  exact (asIso (homologyMap ((contra A).map (push (sphereStep n)).op)
    (n.succ : ℤ))).toLinearEquiv.toAddEquiv

variable {B : Type u} [AddCommGroup B] (m : A →ₗ[ℤ] B)
def post (C : Ch.{u}) : (contra A).obj (.op C) ⟶ (contra B).obj (.op C) where
  f i := ModuleCat.ofHom (show ((C.X i →ₗ[ℤ] A) →ₗ[ℤ] (C.X i →ₗ[ℤ] B)) from
    { toFun := fun g => m.comp g
      map_add' := fun f g => LinearMap.comp_add _ _ _
      map_smul' := by intro r f; ext x; exact map_smul m r (f x) })
  comm' _ _ _ := rfl

lemma post_sq {C D : Ch.{u}} (f : C ⟶ D) :
    (contra A).map f.op ≫ post m C = post m D ≫ (contra B).map f.op := by
  apply HomologicalComplex.Hom.ext
  funext i
  rfl

abbrev changeH (X : BasedSpace.{u}) (n : ℕ) :=
  homologyMap (coeffCochains m X) (n : ℤ)

lemma susp_change (hx : Nonempty (Spaces.basedCells X))
    {x : H X A n} {y : H (suspension X) A (n+1)} (h : Suspended x y) :
    Suspended (changeH m X n x) (changeH m _ (n+1) y) := by
  obtain ⟨p,q,k,hp,hq,_,_,e⟩ := h
  obtain ⟨r,s,hr,hs,hiso⟩ := Ordinary.cones.{u,u} (.id X) hx hx
  have ep : r = p := by
    apply BasedMap.ext
    intro a
    exact Cofiber.coneInd (.id X) (P := fun w => r w = p w)
      (fun b => (hr.1 b).trans (hp.1 b).symm)
      (fun t b => (hr.2 t b).trans (hp.2 t b).symm) a
  subst r
  have eq : s = q := (cancel_epi (coneSeq (.id X)).g).mp (hs.trans hq.symm)
  subst s
  obtain ⟨_,l,hl⟩ := Ordinary.suspensionIso X hx B
  refine ⟨p,q,l,hp,hq,(hl (n : ℤ)).2,?_,?_⟩
  · exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((quasiIso_iff _).mp (hiso B).2.2 (n.succ : ℤ))
  let D := coneSeq (.id X)
  let ψ : D.op.map (contra A) ⟶ D.op.map (contra B) :=
    ⟨post m D.X₃,post m D.X₂,post m D.X₁,(post_sq m D.g).symm,(post_sq m D.f).symm⟩
  have hn := HomologySequence.δ_naturality ψ
    (shortExact_of_degreewise_shortExact _ k) (shortExact_of_degreewise_shortExact _ l)
    (n : ℤ) (n.succ : ℤ) (by simp)
  change connecting k _ _ _ ≫ homologyMap (post m D.X₃) _ =
    changeH m X n ≫ connecting l _ _ _ at hn
  refine (congrArg (fun t => t x) hn.symm).trans ?_
  change homologyMap (post m D.X₃) _ (connecting k _ _ _ x) = _
  rw [e]
  change (homologyMap ((contra A).map q.op) (n.succ : ℤ) ≫
    homologyMap (post m D.X₃) _) y =
    (homologyMap (post m (red (suspension X))) (n.succ : ℤ) ≫
      homologyMap ((contra B).map q.op) _) y
  rw [← homologyMap_comp,← homologyMap_comp,post_sq]

variable {ι : Family.{u}} (hr : Represents ι)

def oriented (hr : Represents ι) (A : Type u) [AddCommGroup A] :
    (n : ℕ) → A ≃+ H (S n) A n
  | 0 => raw hr A 0
  | n+1 => ((oriented hr A n).trans
      (susp_exists (sphere_cells n) A n).choose).trans (step A n).symm

lemma oriented_susp (a : A) (n : ℕ) :
    Suspended (oriented hr A n a)
      (pullH (sphereStep n) A (n+1) (oriented hr A (n+1) a)) := by
  change Suspended _ (step A n ((step A n).symm
    ((susp_exists (sphere_cells n) A n).choose (oriented hr A n a))))
  rw [AddEquiv.apply_symm_apply]
  exact (susp_exists (sphere_cells n) A n).choose_spec _

lemma oriented_change (h0 : Normalized ι) (a : A) (n : ℕ) :
    changeH m (S n) n (oriented hr A n a) = oriented hr B n (m a) := by
  induction n with
  | zero =>
    obtain ⟨c,hc,hv⟩ := h0 A
    obtain ⟨d,hd,hw⟩ := h0 B
    have he : changeH m (K A 0) 0 (ι A 0) = ev ι (coeffMap m 0) := by
      unfold ev
      rw [← hc,← hd]
      exact coeff_zero m c d hv hw
    change homologyMap (coeffCochains m (S 0)) ((0 : ℕ) : ℤ)
      (pullH (letter 0 a) A 0 (ι A 0)) = pullH (letter 0 (m a)) B 0 (ι B 0)
    unfold changeH at he
    unfold ev at he
    rw [coeff_natural,he,← pull_comp]
    have hmap : (coeffMap m 0).comp (letter 0 a) = letter 0 (m a) := by
      apply BasedMap.ext
      intro x
      change coeffMap m 0 (letter 0 a x) = _
      rw [letter_apply,letter_apply]
      exact map_symbol m _ _ _
    rw [hmap]
  | succ n ih =>
    have h := susp_change m (sphere_cells n) (oriented_susp hr a n)
    rw [ih] at h
    unfold changeH at h
    rw [coeff_natural] at h
    exact (step B n).injective (suspended_unique h (oriented_susp hr (m a) n))

def adjust (hr : Represents ι) (A : Type u) [AddCommGroup A] (n : ℕ) : A ≃ₗ[ℤ] A :=
  ((oriented hr A n).trans (raw hr A n).symm).toIntLinearEquiv

def corrected (hr : Represents ι) : Family.{u} :=
  fun A _ n => changeH (adjust hr A n).toLinearMap (K A n) n (ι A n)

lemma cancel_change (e : A ≃ₗ[ℤ] A) (x : H X A n) :
    changeH e.symm.toLinearMap X n (changeH e.toLinearMap X n x) = x := by
  have hc : coeffCochains e.toLinearMap X ≫ coeffCochains e.symm.toLinearMap X =
      𝟙 (RC (pt X) A) := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    apply LinearMap.ext
    intro v
    exact e.symm_apply_apply ((show (red X).X i →ₗ[ℤ] A from g) v)
  change (homologyMap (coeffCochains e.toLinearMap X) (n : ℤ) ≫
    homologyMap (coeffCochains e.symm.toLinearMap X) _) x = _
  rw [← homologyMap_comp,hc,homologyMap_id]
  rfl

lemma corrected_zero (A : Type u) [AddCommGroup A] : corrected hr A 0 = ι A 0 := by
  have he : (adjust hr A 0).toLinearMap = LinearMap.id := by
    ext a
    exact (raw hr A 0).symm_apply_apply a
  change homologyMap (coeffCochains (adjust hr A 0).toLinearMap (K A 0)) ((0 : ℕ) : ℤ) _ = _
  rw [he]
  have h : coeffCochains (LinearMap.id : A →ₗ[ℤ] A) (K A 0) = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  rw [h,homologyMap_id]
  rfl

lemma corrected_eval (g : BasedMap X (K A n)) :
    ev (corrected hr) g = changeH (adjust hr A n).toLinearMap X n (ev ι g) :=
  (coeff_natural _ g (ι A n)).symm

lemma corrected_rep : Represents (corrected hr) := by
  intro A _ n X hx
  obtain ⟨e,he,ha,_⟩ := hr A n X hx
  let d := adjust hr A n
  let j : H X A n ≃ H X A n :=
    ⟨changeH d.toLinearMap X n,changeH d.symm.toLinearMap X n,
      fun x => cancel_change d x,fun x => cancel_change d.symm x⟩
  have hj (f : BasedMap X (K A n)) : (e.trans j) (CofiberSpec.cls f) = ev (corrected hr) f := by
    rw [Equiv.trans_apply,he,corrected_eval]
    rfl
  refine ⟨e.trans j,hj,?_,?_⟩
  · intro f g l hl
    rw [corrected_eval,corrected_eval,corrected_eval,ha f g l hl,map_add]
  · intro Y a f
    rw [hj]
    exact pull_comp a f _

lemma corrected_letter (h0 : Normalized ι) (a : A) (n : ℕ) :
    ev (corrected hr) (letter n a) = oriented hr A n a := by
  rw [corrected_eval]
  let b := (oriented hr A n).symm (raw hr A n a)
  have hb : ev ι (letter n a) = oriented hr A n b :=
    ((oriented hr A n).apply_symm_apply _).symm
  rw [hb,oriented_change _ hr h0]
  apply congrArg (oriented hr A n)
  change (raw hr A n).symm (oriented hr A n b) = a
  unfold b
  rw [AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply]

lemma letter_eq {a : A} {f : BasedMap (S n) (K A n)} (hf : IsLetter a f) :
    f = letter n a := BasedMap.ext fun x => (hf x).trans (letter_apply a x).symm

lemma corrected_coeff (h0 : Normalized ι) : Coefficients (corrected hr) := by
  apply coefficients_of_universal
  intro A B _ _ m n
  apply EMLetters.detect
  intro a f hf
  rw [letter_eq hf]
  have he : (coeffMap m n).comp (letter n a) = letter n (m a) := by
    apply letter_eq
    intro x
    change coeffMap m n (letter n a x) = _
    rw [letter_apply]
    exact map_symbol m _ _ _
  unfold ev
  rw [← coeff_natural,← pull_comp,he]
  change changeH m (S n) n (ev (corrected hr) (letter n a)) =
    ev (corrected hr) (letter n (m a))
  rw [corrected_letter hr h0,corrected_letter hr h0,oriented_change m hr h0]

lemma assemble (a : A) (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB A)) (n : ℕ) :
    (sigma A h n).comp (suspMap (letter n a)) =
      (letter (n+1) a).comp (sphereStep n) := by
  apply BasedMap.ext
  rintro ⟨t,x⟩
  change sigma A h n (suspMk _ t (letter n a x)) =
    letter (n+1) a (sphereStep n (suspMk _ t x))
  rw [letter_apply,letter_apply]
  exact Linearize.assembly_symbol A h n t x a

lemma corrected_susp (h0 : Normalized ι) (A : Type u) [AddCommGroup A]
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB A)) (n : ℕ) :
    Suspended (corrected hr A n) (ev (corrected hr) (sigma A h n)) := by
  obtain ⟨e,he⟩ := susp_exists (EMLetters.cells A n) A n
  obtain ⟨x,hx⟩ := e.surjective (ev (corrected hr) (sigma A h n))
  have hs := he x
  rw [hx] at hs
  suffices x = corrected hr A n by rwa [← this]
  apply EMLetters.detect
  intro a f hf
  rw [letter_eq hf]
  have hp := suspended_pull hs (letter n a) (sphere_cells n)
  unfold ev at hp
  rw [← pull_comp,assemble,pull_comp] at hp
  change Suspended _ (pullH (sphereStep n) A (n+1)
    (ev (corrected hr) (letter (n+1) a))) at hp
  rw [corrected_letter hr h0] at hp
  change _ = ev (corrected hr) (letter n a)
  rw [corrected_letter hr h0]
  have hu := oriented_susp hr a n
  obtain ⟨d,hd⟩ := susp_exists (sphere_cells n) A n
  apply d.injective
  exact (suspended_unique (hd _) hp).trans (suspended_unique hu (hd _))

theorem normalize : EMNormalizationSpec.normalize.{u} := by
  intro ι h0 hr
  refine ⟨corrected hr,?_,corrected_rep hr,corrected_coeff hr h0,corrected_susp hr h0⟩
  intro A _
  rw [corrected_zero]
  exact h0 A

end IndexGeometry.TOP05.EMNormalization

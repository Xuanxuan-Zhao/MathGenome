import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomLocalComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomOpenDescent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomFibreGroups
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs P202Specs.RelativeSingularChains IndexGeometry.TOP05
open scoped unitInterval
namespace IndexGeometry.TOP08.ThomLocalComparison
open ThomFamily ThomAcyclicModels.Spec ThomOpenDescent
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 150000
variable {A B D X Y Z : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)} {r : C(D,Z)} {k : ℕ}

lemma pushHomotopic {U V : BasedSpace.{u}} {a b : BasedMap U V}
    (h : a.hom.HomotopicRel b.hom {U.point}) (n : ℤ) : push a n = push b n := by
  let P : Pair := ⟨U.space,{U.point}⟩
  let Q : Pair := ⟨V.space,{V.point}⟩
  let m (g : BasedMap U V) : P ⟶ Q :=
    ⟨TopCat.ofHom g.hom,by rintro _ rfl; exact g.point_eq⟩
  obtain ⟨H⟩ := h
  have e : P202Specs.PrismHomotopy.PairHomotopy (m a) (m b) :=
    ⟨H.toHomotopy, by rintro t ⟨x,hx⟩; exact (H.eq_fst t hx).trans (by change x = U.point at hx; rw [hx]; exact a.point_eq)⟩
  obtain ⟨_,_,w,_⟩ := JointTopology.Singular.relative ℤ ℤ e
  exact w.symm.homologyMap_eq n

lemma baseIso (baseChange : ThomFamilySpec.baseChange.{u}) (hp : Fibration p) (e : ContinuousMap.HomotopyEquiv Y X) (n : ℤ) :
    IsIso (push (comparison p e.toFun).map n) := by
  obtain ⟨g,h₁,h₂⟩ := baseChange p hp e
  have inv {U V : BasedSpace.{u}} (a : BasedMap U V) (b : BasedMap V U)
      (h : (b.hom.comp a.hom).HomotopicRel (.id _) {U.point}) :
      push a n ≫ push b n = 𝟙 _ := by
    have he := pushHomotopic (a := b.comp a) (b := BasedMap.id U) h n
    have hid : OrdinarySpec.push (BasedMap.id U) = 𝟙 _ :=
      (relativeFunctor OrdinarySpec.sing).map_id ⟨U.space,{U.point}⟩
    unfold push at *
    rw [← homologyMap_comp,Ordinary.push_comp,he,hid,homologyMap_id]
  exact ⟨⟨push g n,inv _ _ h₁,inv _ _ h₂⟩⟩

lemma compose (F : ThomFamilySpec.functorial.{u}) (s : Square p q) (t : Square q r) (i : ℤ) :
    push (t.comp s).map i = push s.map i ≫ push t.map i := by
  unfold push
  rw [F.2,← Ordinary.push_comp,homologyMap_comp]

lemma inverseIso (F : ThomFamilySpec.functorial.{u}) (s : Square p q) (t : Square q p)
    (l : t.comp s = identity p) (r : s.comp t = identity q) (i : ℤ) :
    IsIso (push s.map i) := by
  have unit {A X : TopCat.{u}} (p : C(A,X)) : push (identity p).map i = 𝟙 _ := by
    rw [F.1]
    have h : OrdinarySpec.push (BasedMap.id (space p)) = 𝟙 _ :=
      (relativeFunctor OrdinarySpec.sing).map_id ⟨(space p).space,{(space p).point}⟩
    unfold push
    rw [h,homologyMap_id]
  exact ⟨⟨push t.map i,by rw [← compose F,l,unit],by rw [← compose F,r,unit]⟩⟩

def insertPoint (p : C(A,X)) (x : X) :
    Square (atPoint p x) (pull p (point x).hom.hom) :=
  ⟨⟨fun a => ⟨(PUnit.unit,a.val),a.property.symm⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩,.id _,fun _ => rfl⟩

open ThomSectionChains (K collapse)
def readout (p : C(A,X)) (k i n : ℤ) (h : i+k = n) :
    ((up k).obj (K p)).homology i ⟶ R (space p) n :=
  (upHomology k i (K p)).hom ≫ homologyMap (collapse p) (i+k) ≫
    eqToHom (congrArg (R (space p)) h)

lemma readIso (Q : ThomFamilySpec.quotientCone.{u}) (p : C(A,X)) (k i n : ℤ) (h : i+k = n) :
    IsIso (readout p k i n h) := by
  have := ThomSectionChains.collapseIso Q p
  unfold readout
  infer_instance

lemma castPush (s : Square p q) {m n : ℤ} (h : m = n) :
    push s.map m ≫ eqToHom (congrArg (R (space q)) h) =
      eqToHom (congrArg (R (space p)) h) ≫ push s.map n := by
  subst n
  simp

lemma readNat (s : Square p q) (k i n : ℤ) (h : i+k = n) :
    homologyMap ((up k).map (ThomSectionChains.map s)) i ≫ readout q k i n h =
      readout p k i n h ≫ push s.map n := by
  unfold readout
  rw [← Category.assoc,ThomAcyclicModels.natural,Category.assoc,← Category.assoc
    (homologyMap (ThomSectionChains.map s) _),← homologyMap_comp,
    ThomSectionChains.naturality,homologyMap_comp]
  simp only [Category.assoc]
  exact congrArg (fun z => (upHomology k i (K p)).hom ≫ homologyMap (collapse p) (i+k) ≫ z) (castPush s h)

lemma evalEq (p : C(A,X)) (k : ℕ) (x : X) :
    evaluate p k x = readout (pull p (point x).hom.hom) k 0 k (zero_add _) ≫
      push (forgetPoint p x).map k := by
  unfold evaluate readout
  simp only [Category.assoc,castPush (forgetPoint p x) (zero_add (k : ℤ))]

lemma fibreIso (F : ThomFamilySpec.functorial.{u}) (p : C(A,X)) (x : X) (j : ℤ) :
    IsIso (push (forgetPoint p x).map j) :=
  inverseIso F _ (insertPoint p x) rfl rfl j

lemma evalIso (F : ThomFamilySpec.functorial.{u}) (Q : ThomFamilySpec.quotientCone.{u})
    (p : C(A,X)) (k : ℕ) (x : X) : IsIso (evaluate p k x) := by
  rw [evalEq]
  have := readIso Q (pull p (point x).hom.hom) k 0 k (zero_add _)
  have := fibreIso F p x k
  infer_instance

lemma pullFib (hp : Fibration p) (f : C(Y,X)) : Fibration (pull p f) := by
  intro Z K g e
  obtain ⟨L,h₀,hL⟩ := hp Z (f.comp K) ((comparison p f).total.comp g)
    (fun z => (g z).property.symm.trans (congrArg f (e z)))
  exact ⟨⟨fun z => ⟨(K z,L z),(hL z.1 z.2).symm⟩,
    (K.continuous.prodMk L.continuous).subtype_mk _⟩,
    fun z => Subtype.ext (Prod.ext (e z).symm (h₀ z)),fun _ _ => rfl⟩

lemma overIso (F : ThomFamilySpec.functorial.{u}) (B : ThomFamilySpec.baseChange.{u})
    (hp : Fibration p) (i : C(Y,X)) (j : C(Z,X)) (e : ContinuousMap.HomotopyEquiv Y Z)
    (h : ∀ y, j (e.toFun y) = i y) (n : ℤ) :
    IsIso (push (ThomSectionChains.overMap p i j e.toFun h).map n) := by
  have he : j.comp e.toFun = i := ContinuousMap.ext h
  subst i
  obtain ⟨l,r,_⟩ := ThomSectionChains.composite p j e.toFun
  have := inverseIso F _ _ l r n
  have := baseIso B (pullFib hp j) e n
  change IsIso (push ((comparison (pull p j) e.toFun).comp
    (ThomSectionChains.nest p j e.toFun)).map n)
  rw [compose F]
  infer_instance

lemma arrowIso (F : ThomFamilySpec.functorial.{u}) (B : ThomFamilySpec.baseChange.{u})
    (Q : ThomFamilySpec.quotientCone.{u}) (hp : Fibration p) (k : ℤ)
    {U V : Over X} (g : U ⟶ V) (e : ContinuousMap.HomotopyEquiv U.left V.left)
    (he : e.toFun = g.left.hom) : QuasiIso ((diagram p k).map g) := by
  have hi (n : ℤ) : IsIso (push (arrow p g).map n) := by
    have aux (f : C(U.left,V.left)) (w : ∀ y, V.hom.hom (f y) = U.hom.hom y)
        (hf : e.toFun = f) : IsIso (push (ThomSectionChains.overMap p U.hom.hom V.hom.hom f w).map n) := by
      subst f
      exact overIso F B hp _ _ e w n
    exact aux g.left.hom (fun y => ConcreteCategory.congr_hom (Over.w g) y) he
  rw [quasiIso_iff]
  intro i
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  have := hi (i+k)
  have := readIso Q (pull p U.hom.hom) k i (i+k) rfl
  have := readIso Q (pull p V.hom.hom) k i (i+k) rfl
  exact IsIso.of_isIso_fac_right (readNat (arrow p g) k i (i+k) rfl)

lemma pointZero (F : ThomFamilySpec.functorial.{u}) (T : ThomFamilySpec.homotopy.{u})
    (Q : ThomFamilySpec.quotientCone.{u}) (hp : Spherical p k) (x : X) (i : ℤ) (hi : i ≠ 0) :
    IsZero (((diagram p k).obj (point x)).homology i) := by
  have := readIso Q (pull p (point x).hom.hom) k i (i+k) rfl
  have := fibreIso F p x (i+k)
  exact (asIso (readout (pull p (point x).hom.hom) k i (i+k) rfl ≫
    push (forgetPoint p x).map (i+k))).isZero_iff.mpr
      (ThomFibreGroups.fibreVanishing F T k _ (hp.2 x) (atPoint p x) (i+k) (by omega))

lemma acyclic (F : ThomFamilySpec.functorial.{u}) (T : ThomFamilySpec.homotopy.{u})
    (B : ThomFamilySpec.baseChange.{u}) (Q : ThomFamilySpec.quotientCone.{u})
    (hp : Spherical p k) : Acyclic (diagram p k) := by
  intro n tau i hi
  have : ContractibleSpace (Δ.{u} n) := P202.CupProduct.DiagonalModels.model_contractible n
  obtain ⟨e⟩ := ContractibleSpace.hequiv ThomFamily.pt.{u} (Δ.{u} n)
  let x := tau (e.toFun PUnit.unit)
  let g : point x ⟶ Over.mk tau := Over.homMk (TopCat.ofHom e.toFun) (by rfl)
  have := arrowIso F B Q hp.1 k g e rfl
  exact (asIso (homologyMap ((diagram p k).map g) i)).isZero_iff.mp
    (pointZero F T Q hp x i hi.ne')

def intoPull (p : C(A,X)) (f : C(Y,X)) (y : Y) :
    Square (atPoint p (f y)) (pull p f) :=
  ⟨⟨fun a => ⟨(y,a.val),a.property.symm⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩,.const _ y,fun _ => rfl⟩

lemma positive (a : X) (b : Y) (o : Orientation p k) (o' : Orientation q k)
    (v : Square (atPoint p a) (atPoint q b))
    (h : push v.map k ≫ (o'.localIso b).hom = (o.localIso a).hom) :
    (o.localIso a).inv ≫ push v.map k = (o'.localIso b).inv := by
  apply (cancel_mono (o'.localIso b).hom).mp
  rw [Category.assoc,h,Iso.inv_hom_id,Iso.inv_hom_id]

lemma alongPath (F : ThomFamilySpec.functorial.{u}) (T : ThomFamilySpec.homotopy.{u})
    (hp : Fibration p) (o : Orientation p k) (f : C(Y,X)) {y z : Y} (γ : Path y z) :
    (o.localIso (f y)).inv ≫ push (intoPull p f y).map k =
    (o.localIso (f z)).inv ≫ push (intoPull p f z).map k := by
  let δ := γ.map f.continuous
  let w : C(I × fibre p (f y),X) :=
    ⟨fun a => δ a.1,δ.continuous.comp continuous_fst⟩
  obtain ⟨L,h₀,hL⟩ := hp (fibre p (f y)) w (includePoint p (f y)).total
    (fun a => a.property.trans δ.source.symm)
  let v : Square (atPoint p (f y)) (atPoint p (f z)) :=
    ⟨⟨fun a => ⟨L (1,a),(hL 1 a).trans δ.target⟩,
      (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,.id _,fun _ => rfl⟩
  have hv := o.invariant _ _ δ v L h₀ hL (fun _ => rfl)
  let s := intoPull p f y
  let t := (intoPull p f z).comp v
  let J : s.total.Homotopy t.total :=
    ⟨⟨fun a => ⟨(γ a.1,L a),(hL a.1 a.2).symm⟩,
      ((γ.continuous.comp continuous_fst).prodMk L.continuous).subtype_mk _⟩,
      fun a => Subtype.ext (Prod.ext γ.source (h₀ a)),fun a => Subtype.ext (Prod.ext γ.target rfl)⟩
  let W : s.base.Homotopy t.base :=
    ⟨⟨fun a => γ a.1,γ.continuous.comp continuous_fst⟩,fun _ => γ.source,fun _ => γ.target⟩
  have hh := pushHomotopic (a := s.map) (b := t.map) (T s t J W (fun _ _ => rfl)) k
  change push (intoPull p f y).map k = push ((intoPull p f z).comp v).map k at hh
  rw [hh,compose F,← Category.assoc,positive _ _ o o v hv]

def values (F : ThomFamilySpec.functorial.{u}) (Q : ThomFamilySpec.quotientCone.{u})
    (o : Orientation p k) : Data (diagram p k) := fun x => by
  have := evalIso F Q p k x
  exact (o.localIso x).inv ≫ inv (evaluate p k x)

lemma values_eval (F : ThomFamilySpec.functorial.{u}) (Q : ThomFamilySpec.quotientCone.{u})
    (o : Orientation p k) (x : X) :
    values F Q o x ≫ evaluate p k x = (o.localIso x).inv := by
  have := evalIso F Q p k x
  unfold values
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

lemma endpoint (F : ThomFamilySpec.functorial.{u}) (Q : ThomFamilySpec.quotientCone.{u})
    (o : Orientation p k) (tau : Δ 1 ⟶ X) (i : Fin 2) :
    let y := vertex i PUnit.unit
    values F Q o (tau y) ≫ homologyMap ((diagram p k).map (inclusion tau i)) 0 ≫
      readout (pull p tau.hom) k 0 k (zero_add _) =
    (o.localIso (tau y)).inv ≫ push (intoPull p tau.hom y).map k := by
  intro y
  have h := readNat (arrow p (inclusion tau i)) k 0 k (zero_add _)
  have e : arrow p (inclusion tau i) =
      (intoPull p tau.hom y).comp (forgetPoint p (tau y)) := rfl
  have a := values_eval F Q o (tau y)
  rw [evalEq] at a
  refine (congrArg (fun z => values F Q o (tau y) ≫ z) h).trans ?_
  rw [e,compose F,← Category.assoc (readout _ _ _ _ _) (push _ _) _,← Category.assoc,a]

lemma compatible (F : ThomFamilySpec.functorial.{u}) (T : ThomFamilySpec.homotopy.{u})
    (Q : ThomFamilySpec.quotientCone.{u}) (hp : Fibration p) (o : Orientation p k) :
    Compatible (values F Q o) := by
  intro tau
  have := readIso Q (pull p tau.hom) k 0 k (zero_add _)
  apply (cancel_mono (readout (pull p tau.hom) k 0 k (zero_add _))).mp
  rw [Category.assoc,Category.assoc,endpoint F Q o tau 0,endpoint F Q o tau 1]
  exact alongPath F T hp o tau.hom (PathConnectedSpace.somePath _ _)

lemma evalNat (F : ThomFamilySpec.functorial.{u}) (s : Square p q) (k : ℕ) (x : X) :
    homologyMap ((diagramMap s k).app (point x)) 0 ≫ evaluate q k (s.base x) =
      evaluate p k x ≫ push (OnFibre s x).map k := by
  have w : (forgetPoint q (s.base x)).comp (changeBase s (point x)) =
      (OnFibre s x).comp (forgetPoint p x) := rfl
  rw [evalEq,evalEq,← Category.assoc]
  erw [readNat (changeBase s (point x)) k 0 k (zero_add _)]
  rw [Category.assoc,← compose F,w,compose F,Category.assoc]

lemma pointQI (F : ThomFamilySpec.functorial.{u}) (T : ThomFamilySpec.homotopy.{u})
    (Q : ThomFamilySpec.quotientCone.{u}) (hp : Spherical p k) (o : Orientation p k)
    (a : S X ⟶ diagram p k) (x : X)
    (ha : homologyMap (a.app (point x)) 0 ≫ evaluate p k x = (o.localIso x).inv) :
    QuasiIso (a.app (point x)) := by
  rw [quasiIso_iff]
  intro i
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  by_cases h : i = 0
  · subst i
    have := evalIso F Q p k x
    exact IsIso.of_isIso_fac_right ha
  · exact (P202.SingularDegreeZero.totallyDisconnectedHomology ℤ ℤ ThomFamily.pt.{u} i h).isIso
      (pointZero F T Q hp x i h) _

lemma natural (F : ThomFamilySpec.functorial.{u}) (T : ThomFamilySpec.homotopy.{u})
    (B : ThomFamilySpec.baseChange.{u}) (Q : ThomFamilySpec.quotientCone.{u})
    (hq : Spherical q k) (o : Orientation p k) (o' : Orientation q k)
    (s : Square p q) (hs : ∀ x, push (OnFibre s x).map k ≫ (o'.localIso (s.base x)).hom =
        (o.localIso x).hom)
    (a : S X ⟶ diagram p k) (b : S Y ⟶ diagram q k)
    (ha : ∀ x, homologyMap (a.app (point x)) 0 ≫ evaluate p k x = (o.localIso x).inv)
    (hb : ∀ y, homologyMap (b.app (point y)) 0 ≫ evaluate q k y = (o'.localIso y).inv) :
    ∀ (U : Over X) (i : ℤ),
        homologyMap (a.app U ≫ (diagramMap s k).app U) i =
          homologyMap (b.app ((Over.map (TopCat.ofHom s.base)).obj U)) i := by
  let G := Over.map (TopCat.ofHom s.base)
  apply ThomAcyclicModels.uniqueness (G ⋙ diagram q k)
    (ThomAcyclicModels.baseChange _ _ (acyclic F T B Q hq))
    (a ≫ diagramMap s k) (Functor.whiskerLeft G b)
  intro x
  have := evalIso F Q q k (s.base x)
  change homologyMap (a.app (point x) ≫ (diagramMap s k).app (point x)) 0 =
    homologyMap (b.app (point (s.base x))) 0
  apply (cancel_mono (evaluate q k (s.base x))).mp
  rw [homologyMap_comp,Category.assoc,evalNat F,← Category.assoc,ha,hb]
  exact positive _ _ o o' _ (hs x)

theorem comparison : Spec.comparison.{u} := by
  intro F T _ B Q k
  have ex {A X : TopCat.{u}} (p : C(A,X)) (hp : Spherical p k) (o : Orientation p k) :
      ∃ a : S X ⟶ diagram p k, ∀ x, homologyMap (a.app (point x)) 0 ≫
        evaluate p k x = (o.localIso x).inv := by
    obtain ⟨a,ha⟩ := ThomAcyclicModels.existence _ (acyclic F T B Q hp)
      (values F Q o) (compatible F T Q hp.1 o)
    exact ⟨a,fun x => by rw [ha]; exact values_eval F Q o x⟩
  refine ⟨fun p hp o => (ex p hp o).choose,?_,?_,?_⟩
  · intro A X p hp o x
    have h := (ex p hp o).choose_spec x
    exact ⟨h,pointQI F T Q hp o _ x h⟩
  · intro A X p hp U V g e he
    exact arrowIso F B Q hp.1 k g e he
  · intro A D X Y p q hp hq o o' s hs
    exact natural F T B Q hq o o' s hs _ _ (ex p hp o).choose_spec (ex q hq o').choose_spec

end IndexGeometry.TOP08.ThomLocalComparison

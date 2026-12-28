import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HKClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFibrationComparison
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology P202.Topology Function
open P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
open P202Specs.UniversalCoefficientsCohomology
open scoped unitInterval
namespace JointTopology.Homotopy.C3_12
open HCG (forgetK)
open Spec HCG.Spec HReplacements.Spec HPi.Spec HRel.Spec C1_2.Spec
open HUniversal.Spec C3_6.Spec HTrunc.Spec HKClass.Spec C1_4.Spec
open HDiskClass.Spec (Family Absolute Volume formula specializes R rep)
open private replacement from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_11
open private moveBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {E B Y X A : Type u} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace Y] [TopologicalSpace X] [AddCommGroup A]
  {e : E} {b : B} {y : Y} {n : ℕ}

/-- The reversed deformation of the cylinder lifts w to the mapping-path replacement. -/
lemma liftCylinder [Generated E] [Generated B] (q : basedMap e b)
    (w : C(reducedCylinder q,Y)) (k : PointedMap B Y b y)
    (hk : ∀ z, k.map z = w (reducedTarget q z)) :
    ∃ D : C(reducedCylinder q,mappingPath k.map),
      D (reducedIn q e) = center k ∧
      (∀ z, pathProj k.map (D z) = w z) ∧
      ∀ z, pathSource k.map (D z) = reducedProj q z := by
  obtain ⟨gen,_,he,_,_,hp,_,H,h0,h1,hfix⟩ := HCylinder.reduced q
  let T : reducedCylinder q × I → Y := fun z =>
    w (H (forgetK.symm (z.1,unitInterval.symm z.2)))
  have ht : Continuous T := w.continuous.comp (H.continuous.comp
    ((HCGMaps.product _ I).comp (continuous_fst.prodMk (by fun_prop))))
  let L : reducedCylinder q → pathSpace Y := fun z =>
    forgetK.symm ⟨fun t => T (z,t),ht.comp (continuous_const.prodMk continuous_id)⟩
  have hl : Continuous L := (HCGMaps.paths L).mpr ht
  have start (z) : forgetK (L z) 0 = k.map (reducedProj q z) := by
    change T (z,0) = _
    unfold T
    rw [unitInterval.symm_zero,h1, hk]
  let D : C(reducedCylinder q,mappingPath k.map) :=
    ⟨fun z => forgetK.symm ⟨(reducedProj q z,L z),start z⟩,
      HCGMaps.liftContinuous (Continuous.subtype_mk (hp.prodMk hl) _)⟩
  refine ⟨D,?_,?_,fun _ => rfl⟩
  · rw [he]
    apply forgetK.injective
    apply Subtype.ext
    refine Prod.ext rfl (forgetK.injective (ContinuousMap.ext fun t => ?_))
    change T (reducedTarget q b,t) = y
    unfold T
    rw [hfix,← hk,k.point]
  · intro z
    change T (z,1) = _
    unfold T
    rw [unitInterval.symm_one,h0]

/-- Evaluation of the relative pullback on a disk can be computed by
pushing its representative through the collapse and the classifying map. -/
lemma diskEval [CWStructure X] (S : Subcomplex X) (x : S)
    (a : cohom A (n+2) y)
    (v : PointedMap (HCWQuotient.Collapse S.carrier) Y
        (HCWQuotient.proj S.carrier x.val) y)
    (r : relativeCube (n+2) S.carrier x)
    (t : relativeCube (n+2) {y} ⟨y,rfl⟩)
    (ht : ∀ p, t.val p = v.map (HCWQuotient.proj S.carrier (r.val p)))
    (z : ∀ i, Volume.{u} (i+1)) (g : Family.{u}) (hg : formula z g) :
    evaluation ℤ A _ ((n+3 : ℕ) : ℤ) (relativePull S x a v) (g (n+1) X _ x (cls r)) =
    evaluation ℤ A _ ((n+3 : ℕ) : ℤ) a (g (n+1) Y _ ⟨y,rfl⟩ (cls t)) := by
  let p := collapseMap S x
  let m : boundaryPair _ {HCWQuotient.proj S.carrier x.val} ⟶ boundaryPair Y {y} :=
    ⟨TopCat.ofHom v.map,by rintro u (hu : u = _); subst u; exact v.point⟩
  have eq : rep t = (rep r ≫ p) ≫ m := by
    apply PairMap.ext
    exact TopCat.hom_ext (ContinuousMap.ext fun u => ht u.down)
  have h₁ := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ A A
    (BCellCoh.rel.map p) LinearMap.id ((n+3 : ℕ) : ℤ) (pull v a) (g (n+1) X _ x (cls r))
  have h₂ := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ A A
    (chain v) LinearMap.id ((n+3 : ℕ) : ℤ) a ((R (n+3)).map p (g (n+1) X _ x (cls r)))
  rw [P202.UniversalCoefficientsCohomology.dualMap_id,LinearMap.id_apply] at h₁ h₂
  refine h₁.trans (h₂.trans ?_)
  rw [hg,hg,eq,Functor.map_comp,Functor.map_comp]
  rfl

lemma comparison [Generated E] [Generated B] (q : basedMap e b)
    (l : positivePi (n+1) (F q) (o q) ≃* Multiplicative A)
    [CWStructure (reducedCylinder q)] (S : Subcomplex (reducedCylinder q)) (x : S)
    (hs : S.carrier = Set.range (reducedIn q)) (hx : x.val = reducedIn q e)
    (z : ∀ i, Volume.{u} (i+1)) (g : Family.{u}) (f : Absolute.{u})
    (hg : formula z g) (sp : specializes g f)
    [CWStructure Y] (M : Model A (n+2) Y) (a : cohom A (n+2) M.point)
    (h : Hure.{u}) (ha : realizes h M a)
    (agree : ∀ [PathConnectedSpace Y] (u : positivePi (n+2) Y M.point),
      h (n+2) Y M.point u = project (n+2) M.point (f (n+1) Y M.point u))
    (v : PointedMap (HCWQuotient.Collapse S.carrier) Y
        (HCWQuotient.proj S.carrier x.val) M.point)
    (w : C(reducedCylinder q,Y)) (k : PointedMap B Y b M.point)
    (hw : ∀ u, w u = v.map (HCWQuotient.proj S.carrier u))
    (zero : ∀ u ∈ S.carrier, w u = M.point)
    (hk : ∀ u, k.map u = w (reducedTarget q u))
    (ev : ∀ c : CubeMap (n+2) (o q), ∃ r : relativeCube (n+2) S.carrier x,
      (∀ u, r.val (u,1) = reducedIn q (source q (c.val u))) ∧
      evaluation ℤ A _ ((n+3 : ℕ) : ℤ) (relativePull S x a v)
        (g (n+1) _ _ x (cls r)) = (l (cubeClass c)).toAdd) :
    ∃ j : C(E,hofib k.map M.point),
      (∀ u, pathSource k.map (forgetK (j u)).val = q.val u) ∧
      (forgetK (j e)).val = center k ∧ compatible q k n l M.label j := by
  let := HUniversal.paths M
  let := C1_6.cwGenerated Y
  obtain ⟨D,de,dp,ds⟩ := liftCylinder q w k hk
  have hi := (HCylinder.reduced q).2.1
  have stop (u) : pathProj k.map (D (reducedIn q u)) = M.point :=
    (dp _).trans (zero _ (hs.symm ▸ Set.mem_range_self u))
  let j : C(E,hofib k.map M.point) :=
    ⟨fun u => forgetK.symm ⟨D (reducedIn q u),stop u⟩,
      HCGMaps.liftContinuous (Continuous.subtype_mk (D.continuous.comp hi) _)⟩
  refine ⟨j,fun u => ds _,de,?_⟩
  intro c
  obtain ⟨r,top,eval⟩ := ev c
  obtain ⟨_,hp,_⟩ := HPathFib.endpoint k.map
  let p : C(mappingPath k.map,Y) := ⟨_,hp⟩
  let d := center k
  let s : relativeCube (n+2) (C1_8.Spec.F p d) (C1_8.Spec.pt p d) :=
    ⟨D.comp r.val,fun u hu => (congrArg D ((r.property.1 u hu).trans hx)).trans de,
      fun u hu => (dp _).trans (zero _ (r.property.2 hu))⟩
  let b' := C1_8.project p d s
  have proj (u) : pathProj k.map (s.val u) = b'.val (snoc u) :=
    (C1_8.evalProject p d s u).symm
  refine ⟨b',s,?_,proj,fun u => congrArg D (top u)⟩
  obtain ⟨t,ht,et⟩ := (sp (n+1) Y M.point).2.2 b'
  have eq (u) : t.val u = v.map (HCWQuotient.proj S.carrier (r.val u)) :=
    (ht u).trans ((proj u).symm.trans ((dp _).trans (hw _)))
  have val := ha (cubeClass b')
  rw [agree] at val
  erw [et] at val
  exact congrArg Multiplicative.ofAdd (val.symm.trans
    ((diskEval S x a v r t eq z g hg).symm.trans eval))

open C1_8.Spec (pt proj delta lastMap)

/-- Below the critical degree use projection, in that degree use the
connecting map, and above it both groups vanish. -/
lemma fromSequence [Generated X] [Generated Y] [PathConnectedSpace X]
    [PathConnectedSpace E] (p : C(X,Y)) (hp : C1_5.Spec.IsSerreFibration p) (d : X)
    (J : PointedMap E (C1_8.Spec.F p d) e (pt p d))
    (lo : ∀ i, i ≤ n → Bijective (higherInduced i ((incl (pt p d)).comp J)))
    (hi : Truncated d (n+1)) (top : Truncated e (n+2))
    (van : ∀ i, i ≠ n+2 → Subsingleton (positivePi i Y (p d)))
    (mid : ∀ L : C1_8.Spec.Comparison p d,
      (∀ i (a : CubeMap (i+1) (p d)) (r : relativeCube i (C1_8.Spec.F p d) (pt p d)),
        (∀ z, p (r.val z) = a.val (snoc z)) → L i (cls r) = cubeClass a) →
      Bijective (delta p d L (n+1)) → Bijective (higherInduced (n+1) J)) :
    weakEquivalence J.map := by
  obtain ⟨L,_,lift,_,_,mul,ker,im,kern,last,comp,_⟩ := C1_8.sequence p hp d
  have pc : PathConnectedSpace (C1_8.Spec.F p d) := by
    apply pathConnectedSpace_iff_zerothHomotopy.mpr
    refine ⟨⟨ZerothHomotopy.mk (pt p d)⟩,?_⟩
    have all (a : PathComponents (C1_8.Spec.F p d)) : a = ZerothHomotopy.mk (pt p d) := by
      obtain ⟨b,rfl⟩ := (comp a).mpr (Subsingleton.elim _ _)
      exact (last b).mp ⟨1,(van 0 (by omega)).elim _ _⟩
    exact ⟨fun a b => (all a).trans (all b).symm⟩
  have inj (i) (ne : i ≠ n+1) : Injective (higherInduced i (incl (pt p d))) := by
    apply (injective_iff_map_eq_one _).mpr
    intro a ha
    obtain ⟨b,rfl⟩ := (ker i a).mpr ha
    exact (kern i b).mp ⟨1,(van (i+1) (by omega)).elim _ _⟩
  refine ⟨bijective_of_subsingleton' _,?_⟩
  intro i t
  apply moveBij J.map i (PathConnectedSpace.somePath e t)
  suffices Bijective (higherInduced i J) by
    exact C3_6.forgetPoint J i this
  rcases lt_trichotomy i (n+1) with lt|eq|gt
  · have low := lo i (by omega)
    rw [higherInduced_comp,MonoidHom.coe_comp] at low
    exact low.of_comp_left (inj i lt.ne)
  · subst i
    apply mid L lift
    let δ := MonoidHom.mk' (delta p d L (n+1)) (mul (n+1))
    change Bijective δ
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      intro a ha
      obtain ⟨b,rfl⟩ := (kern (n+1) a).mpr ha
      rw [(hi (n+2) (by omega)).elim b 1,map_one]
    · intro a
      exact (ker (n+1) a).mpr ((hi (n+1) (by omega)).elim _ _)
  · have := top i (by omega)
    have : Subsingleton (positivePi i _ (pt p d)) := by
      let : Subsingleton (HigherPi (i+1) X (pt p d).val) := hi i (by omega)
      exact (inj i gt.ne').subsingleton
    exact bijective_of_subsingleton' _

lemma weak [Generated E] [Generated B] [Generated Y] [PathConnectedSpace E]
    [PathConnectedSpace B] (q : C(E,B)) (e : E)
    (low : ∀ i, i+1 ≤ n+1 → Bijective (higherInduced i (proj q e)))
    (high : Truncated (q e) (n+1)) (top : Truncated e (n+2))
    (k : PointedMap B Y (q e) y)
    (van : ∀ i, i ≠ n+2 → Subsingleton (positivePi i Y y))
    (m : positivePi (n+2) Y y ≃* Multiplicative A)
    (j : C(E,hofib k.map y))
    (overBase : ∀ u, pathSource k.map (forgetK (j u)).val = q u)
    (je : (forgetK (j e)).val = center k) :
    let Q : basedMap e (q e) := ⟨q,rfl⟩
    ∀ l : positivePi (n+1) (F Q) (o Q) ≃* Multiplicative A,
      compatible Q k n l m j → weakEquivalence j := by
  intro Q l compat
  obtain ⟨gen,hp,hf⟩ := HPathFib.endpoint k.map
  let p : C(mappingPath k.map,Y) := ⟨_,hp⟩
  let d := center k
  obtain ⟨hc,wc⟩ := replacement k.map
  let c : C(B,mappingPath k.map) := ⟨_,hc⟩
  let s : C(mappingPath k.map,B) := ⟨_,HReplacements.continuous_pathSource k.map⟩
  have ws : weakEquivalence s :=
    (HWeakLaws.twoOfThree c s).2.2 wc (homeomorph_weakHomotopyEquivalence (Homeomorph.refl B))
  have pc : PathConnectedSpace (mappingPath k.map) :=
    pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨ZerothHomotopy.mk d⟩,ws.1.injective.subsingleton⟩
  have hi : Truncated d (n+1) := by
    intro i h
    let : Subsingleton (positivePi i B (s d)) := high i h
    exact (ws.2 i d).1.subsingleton
  obtain ⟨hu,wu⟩ := HCGMaps.weak (C1_8.Spec.F p d)
  let u : C(hofib k.map y,C1_8.Spec.F p d) := ⟨forgetK,hu⟩
  let J : PointedMap E _ e (pt p d) := ⟨u.comp j,Subtype.ext je⟩
  apply (HWeakLaws.twoOfThree j u).2.1 wu
  change weakEquivalence J.map
  refine fromSequence p (HKClass.serre hf) d J ?_ hi top van ?_
  · intro i h
    have eq : proj q e = (proj s d).comp ((incl (pt p d)).comp J) := by
      unfold proj PointedMap.comp
      congr 1
      exact ContinuousMap.ext fun a => (overBase a).symm
    have bij := low i (by omega)
    rw [eq,higherInduced_comp,MonoidHom.coe_comp] at bij
    exact bij.of_comp_left (ws.2 i d).1
  · intro L lift bij
    let r : PointedMap _ _ (o Q) e := ⟨HFiberWeak.src q (q e),rfl⟩
    have br : Bijective (higherInduced (n+1) r) :=
      HKClass.fiberBij q e (n+1) (high _ (by omega)) (high _ (by omega))
    apply (br.of_comp_iff _).mp
    have eq : higherInduced (n+1) J ∘ higherInduced (n+1) r =
        delta p d L (n+1) ∘ m.symm ∘ l := by
      funext a
      obtain ⟨f,rfl⟩ := cubeClass_surjective a
      obtain ⟨b,t,label,pr,face⟩ := compat f
      have inv : (L (n+2)).symm (m.symm (l (cubeClass f))) = cls t := by
        rw [← label, MulEquiv.symm_apply_apply]
        exact (L _).symm_apply_eq.mpr (lift _ b t pr).symm
      change cubeClass (cubeMap J (cubeMap r f)) =
        boundary (n+1) ((L (n+2)).symm (m.symm (l (cubeClass f))))
      rw [inv]
      change _ = cubeClass (topFace t)
      exact congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun z => Subtype.ext (face z).symm))
    rw [eq]
    exact bij.comp (m.symm.bijective.comp l.bijective)

lemma principalOfClass [CWStructure E] [CWStructure B] [PathConnectedSpace E]
    [PathConnectedSpace B] (q : C(E,B)) (e : E)
    (low : ∀ i, i+1 ≤ n+1 → Bijective (higherInduced i (proj q e)))
    (high : Truncated (q e) (n+1)) (top : Truncated e (n+2)) :
    let Q : basedMap e (q e) := ⟨q,rfl⟩
    ∀ l : positivePi (n+1) (F Q) (o Q) ≃* Multiplicative A,
      construction Q n l → principal Q n l := by
  intro Q l build
  let := C1_6.cwGenerated E
  let := C1_6.cwGenerated B
  obtain ⟨cw,S,x,_,_,hs,hx,_,G,_,_,d,tr,h,z,g,f,hn,hg,sp,agree,_,_,
    c,idc,_,Y,ty,cy,M,a,ha,repr,v,w,k,κ,hv,hw,zero,hk,pullk,_⟩ := build
  let := C1_6.cwGenerated Y
  obtain ⟨j,overBase,je,compat⟩ := comparison Q l S x hs hx z g f hg sp M a h ha
    (fun u => agree (n+1) Y M.point u) v w k hw zero hk (by
      intro b
      obtain ⟨r,hr,er⟩ := tr b
      refine ⟨r,fun u => (hr u).2 1 0 (by norm_num),?_⟩
      rw [hv,← er]
      refine (idc _).trans ?_
      simp)
  exact ⟨Y,ty,cy,M,h,a,κ,k,j,hn,ha,repr,pullk,overBase,compat,
    weak q e low high top k M.vanishes M.label j overBase je l compat⟩

theorem principalStages : Spec.principalStages.{u} := by
  intro X _ _ _ x hx simple
  obtain ⟨P,q,tower,classes⟩ := HKClass.kClass X x hx simple
  refine ⟨P,q,tower,?_⟩
  intro n e Q l
  let U := P (n+2)
  let V := P (n+1)
  have eq := (tower (n+1)).2.1
  have he : q (n+1) e = V.i x := DFunLike.congr_fun eq x
  exact principalOfClass (A := additivePi (n+1) X x) (q (n+1)) e
    (HKClass.bond U V _ eq) (he.symm ▸ V.high) U.high l (classes n l)

end JointTopology.Homotopy.C3_12

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Reflection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BottKoszul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result5_4

noncomputable section
open scoped OnePoint InnerProductSpace unitInterval
open Topology
namespace IndexGeometry.GEO12.Reflection
open TOP05 ProductSpec DirectImageSpec ThomIsoSpec SymbolSpec TopIndexSpec IndexNormalSpec
open ReflectionSpec DirectImageIsotopy DirectImageIndependence TopIndex
open Gluing
open Products (pb pb_of)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000

section
variable {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    {A : Data P E g} {B : Theory}
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]
    [LocallyCompactSpace Z] [T2Space Z]
    {j : X → P.space} {k : Inside (relative A) → Y}

lemma unique {F : Kc X →+ Kc Y} (h : Image A B j k F) (hk : IsOpenEmbedding k) :
    ∀ H, Image A B j k H ↔ H = F := by
  intro H
  refine ⟨?_,fun e => e.symm ▸ h⟩
  obtain ⟨u,a,hu,ha,hF⟩ := h
  rintro ⟨v,b,hv,hb,hH⟩
  have eu := reads_unique hu hv
  have ea := extension_eq ha hb ⟨fun _ => k,rfl,rfl,hk.prodMap IsOpenEmbedding.id⟩
  subst v
  subst b
  exact AddMonoidHom.ext fun x => (hH x).trans (hF x).symm

lemma existsImage (A : Data P E g) (B : Theory) {k : Inside (relative A) → Y}
    (hj : IsOpenEmbedding j) (hr : Set.range j = P.subᶜ) (hk : IsOpenEmbedding k) :
    ∃ F, Image A B j k F := by
  obtain ⟨u,hu⟩ := readsExists _ _ hj hr
  obtain ⟨a,ha⟩ := extensionExists _ _ hk
  obtain ⟨e,he⟩ := B.iso _ _ _ A 0
  exact ⟨a.comp (e.toAddMonoidHom.comp u.toAddMonoidHom),u,a,hu,ha,
    fun x => congrArg a (he (u x))⟩

lemma reindex {k : Inside P → Y} {a : KU P 0 →+ Kc Y}
    (ha : ExtendsByZero P k a) (t : Y ≃ₜ Y) :
    ExtendsByZero P (t.symm ∘ k) ((change t).toAddMonoidHom.comp a) := by
  obtain ⟨c,p,hc,hs,hp,ha⟩ := ha
  let := compactPair P.closed
  let := hausdorffPair P.closed
  let f := liftMap t
  refine ⟨c.comp f,(pb f).comp p,?_,?_,BundleGroup.composition f c _ _ (pb_of f) hp,
    fun x => congrArg (pb f) (ha x)⟩
  · intro u
    change c ↑(t (t.symm (k u))) = _
    rw [Homeomorph.apply_symm_apply,hc]
  · intro z hz
    apply hs
    rintro ⟨u,hu⟩
    exact hz ⟨u,t.onePointCongr.injective
      ((congrArg OnePoint.some (t.apply_symm_apply (k u))).trans hu)⟩

lemma pullsChange (t : X ≃ₜ X) : Pulls t (change t) :=
  ⟨t,_,fun _ => rfl,pb_of (liftMap t),fun _ => rfl⟩

theorem chart : chartType := by
  intro P E g A B X _ _ _ Y _ _ _ j k s t hj hr hk
  obtain ⟨F,h⟩ := existsImage A B hj hr hk
  let G := (change t).toAddMonoidHom.comp (F.comp (change s).toAddMonoidHom)
  refine ⟨_,_,F,G,pullsChange s,pullsChange t,unique h hk,
    unique ?_ (t.symm.isOpenEmbedding.comp hk),fun _ => rfl⟩
  obtain ⟨u,a,hu,ha,hF⟩ := h
  exact ⟨_,_,readChange hu s,reindex ha t,fun x => congrArg (change t) (hF (change s x))⟩

theorem closedCharts : closedChartsType := by
  intro P E g A B M N _ _ _ _ j k
  exact chart A B j k (Symbol.reflection M) (Symbol.reflection N)

lemma composeExtension {k : Inside P → Z} {a : KU P 0 →+ Kc Z}
    (ha : ExtendsByZero P k a) {l : Z → Y}
    {f : Kc Z →+ Kc Y} (hf : Push l f) :
    ExtendsByZero P (l ∘ k) (f.comp a) := by
  let := compactPair P.closed
  let := hausdorffPair P.closed
  obtain ⟨c,p,hc,hs,hp,ha⟩ := ha
  obtain ⟨d,q,hd,ht,hq,hf⟩ := hf
  refine ⟨c.comp d,q.comp p,?_,?_,BundleGroup.composition d c q p hq hp,
    fun x => (hf (a x)).trans (congrArg q (ha x))⟩
  · intro u
    change c (d ↑(l (k u))) = _
    rw [hd,hc]
  · intro y hy
    apply hs
    rintro ⟨u,hu⟩
    by_cases h : y ∈ Set.range (fun z => (↑(l z) : OnePoint Y))
    · obtain ⟨z,rfl⟩ := h
      rw [hd] at hu
      exact hy ⟨u,congrArg (fun z => (↑(l z) : OnePoint Y)) (OnePoint.coe_injective hu)⟩
    · rw [ht y h] at hu
      cases hu

theorem compactModel : compactModelType := by
  intro P E g A B X _ _ _ Z _ _ _ j k hj hr hk
  obtain ⟨F,h⟩ := existsImage A B hj hr hk
  refine ⟨F,h,?_⟩
  intro W _ _ _ l hl
  obtain ⟨c,p,f,hc,hs,hp,hf⟩ := Support.extension l hl
  have hp' : Push l f := ⟨c,p,hc,hs,hp,hf⟩
  refine ⟨f,hp',unique ?_ (hl.comp hk)⟩
  obtain ⟨u,a,hu,ha,hF⟩ := h
  exact ⟨u,_,hu,composeExtension ha hp',fun x => congrArg f (hF x)⟩
end

theorem splitting : splittingType := by
  intro P E g A B X _ _ _ Y _ _ _ j M k l hk hl D hD hc
  constructor
  · intro t z
    have negShift {W : Type} [AddCommGroup W] [Module ℝ W]
        (d : Module.End ℝ W) (v : W) : -v + t • d (-v) = -(v + t • d v) := by
      rw [map_neg,smul_neg,neg_add]
    simp [shift,SymbolSpec.flip]
    exact negShift (D z.proj) z.snd
  intro F G hF hG
  have inv (t : ℝ) (p : CoT M) : shift D (-t) (shift D t p) = p := by
    have back {W : Type} [AddCommGroup W] [Module ℝ W]
        (d : Module.End ℝ W) (v : W) (h : d (d v) = 0) :
        v + t • d v + -t • d (v + t • d v) = v := by
      simp [map_add,map_smul,h,add_assoc]
    exact congrArg (fun v : Cov M p.proj => (⟨p.proj,v⟩ : CoT M))
      (back (D p.proj) p.snd (hD _ _))
  let e : CoT M × I ≃ₜ CoT M × I :=
    { toFun := fun p => (shift D p.2.val p.1,p.2)
      invFun := fun p => (shift D (-p.2.val) p.1,p.2)
      left_inv := fun p => Prod.ext (inv _ _) rfl
      right_inv := fun p => Prod.ext (by simpa using inv (-p.2.val) p.1) rfl
      continuous_toFun := (hc.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).prodMk continuous_snd
      continuous_invFun := (hc.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd).neg)).prodMk continuous_snd }
  obtain ⟨u,a,hu,ha,hF⟩ := hF
  obtain ⟨v,b,hv,hb,hG⟩ := hG
  have he : DirectImageIsotopy.Joined (l ∘ k) (l ∘ shift D 1 ∘ k) := by
    refine ⟨fun t => l ∘ shift D t.val ∘ k,?_,rfl,
      (hl.prodMap IsOpenEmbedding.id).comp
        (e.isOpenEmbedding.comp (hk.prodMap IsOpenEmbedding.id))⟩
    funext p
    simp [shift]
  have ea := extension_eq ha hb he
  have eu := reads_unique hu hv
  subst b
  subst v
  exact AddMonoidHom.ext fun x => (hF x).trans (hG x).symm

theorem euclidean : ReflectionSpec.euclidean := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,b,hb,h⟩ := TopIndex.topologicalIndex
  refine ⟨b,hb,?_⟩
  intro M hc
  obtain ⟨_,_,ht,hl,a,J,ha,_,com⟩ := h M hc
  refine ⟨ht,hl,a,J,ha,?_⟩
  intro n i hi
  let r := change (reflect n)
  let F := (b n).symm.toAddMonoidHom.comp J
  let G := r.toAddMonoidHom.comp (F.comp a.toAddMonoidHom)
  have hf (x) : b n (F x) = J x := (b n).apply_symm_apply _
  refine ⟨r,F,G,pullsChange (reflect n),fun x =>
    ⟨rfl,hf x,(congrArg (b n) (r.symm_apply_apply (F (a x)))).trans (hf _)⟩,?_⟩
  intro C hC T h B
  obtain ⟨d,u,c,_,_,hd,hu,hua,hd',hL,hc',_,_,_,hj⟩ := com i hi C hC T h B
  have eq (x) : F x = c (thom T.A B.e B.r B.m 0 (u x)) :=
    (b n).injective ((hf x).trans (hj x).1)
  exact ⟨d,fun z => (hd z).2,hd',hL,⟨u,c,hu,hc',eq⟩,
    ⟨_,_,hua,reflectedExtension hc',fun x => congrArg r (eq (a x))⟩⟩

open KoszulSpec Vertical BottKoszul
section
variable {W : Type} [AddCommGroup W] [Module ℂ W] {r : ℕ}
    (U : W ≃ₗ[ℂ] Space r)

def formsIso : Forms W ≃ₗ[ℂ] Forms (Space r) :=
  { Koszul.restrictForms U.symm.toLinearMap with
    invFun := Koszul.restrictForms U.toLinearMap
    left_inv := by
      intro a
      funext n
      ext w
      change a n (U.symm ∘ U ∘ w) = _
      exact congrArg (a n) (funext fun i => U.symm_apply_apply (w i))
    right_inv := by
      intro a
      funext n
      ext w
      change a n (U ∘ U.symm ∘ w) = _
      exact congrArg (a n) (funext fun i => U.apply_symm_apply (w i)) }

lemma transport (x : W) (f : Module.Dual ℂ W)
    (hf : ∀ y, f y = ⟪U x,U y⟫_ℂ) (a : Forms W) :
    formsIso U (symbol x f a) =
      symbol (U x) (innerₛₗ ℂ (U x)) (formsIso U a) := by
  funext n
  ext w
  change symbol x f a n (U.symm ∘ w) = _
  have h : contract x a n (U.symm ∘ w) = contract (U x) (formsIso U a) n w := by
    change a (n+1) (Matrix.vecCons x (U.symm ∘ w)) =
      a (n+1) (U.symm ∘ Matrix.vecCons (U x) w)
    congr 1
    funext i
    cases i using Fin.cases
    · exact (U.symm_apply_apply x).symm
    · rfl
  simp only [symbol,Pi.add_apply,_root_.add_apply,h]
  congr 1
  cases n with
  | zero => rfl
  | succ n =>
    simp only [wedge,AlternatingMap.alternatizeUncurryFin_apply,LinearMap.smulRight_apply,
      _root_.smul_apply,innerₛₗ_apply_apply,Function.comp_apply,hf,U.apply_symm_apply]
    rfl
end

theorem vertical : verticalType := by
  intro P E g A p r V _ _ e U hU
  let m := A.model.L.form (KoszulSpec.base E g p)
  let L := (m.trans (formsIso U)).trans (identify r)
  refine ⟨L,?_,?_⟩
  · intro a b
    change identify r (formsIso U (m (a,-b))) =
      Vertical.grading r (readForms r (formsIso U (m (a,b))))
    rw [readGrade]
    apply congrArg (identify r)
    funext n
    ext w
    exact congrArg (fun q => q (U.symm ∘ w))
      (A.model.L.parity (KoszulSpec.base E g p) a b n)
  intro v η hv
  constructor
  · intro i
    rw [hv]
    simp [z,sub_eq_add_neg]
  intro a
  let x := E.vector p.val
  change identify r (formsIso U (A.model.L.form _ (RelativeKSpec.operator A.model.D p a))) =
    bott e v η (identify r (formsIso U (m a)))
  rw [A.model.formula,matchSymbol,← hv]
  exact congrArg (identify r) (transport U x (KoszulSpec.flat E g _ x) (fun y => hU y x) (m a))


open RelativeKSpec
/-- A representative before restriction to the graph in ThomIsoSpec.act.
The second operator is exactly the one identified in vertical. -/
lemma gradedProduct {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    (A : Data P E g) (B : Theory) (x : KU P 0) :
    ∃ (a : Triple (Products.cube P 0).sub)
      (H K : PlaneBundle ℂ (Products.cube P 0).space) (d : OddFamily H K),
      RelativeKSpec.mk a = B.e P 0 x ∧ Extends a d ∧
      ∃ s : Seam (Products.cube P 0).sub (spherePair A).sub d A.model.D,
        B.m (Products.cube P 0) (spherePair A) (B.e P 0 x) (RelativeKSpec.mk A.model.rep) =
          RelativeKSpec.mk (triple d A.model.D s) := by
  letI := A.compact
  letI := A.haus
  obtain ⟨a,ha⟩ : ∃ a : Triple (Products.cube P 0).sub,
      RelativeKSpec.mk a = B.e P 0 x := Quotient.exists_rep _
  obtain ⟨H,K,d,hd⟩ := B.laws.extension _ a
  have hv : Extends A.model.rep A.model.D :=
    ⟨⟨fun _ => LinearEquiv.refl _ _,by intro T _ b v h; exact h,
      by intro T _ b v h; exact h⟩,
     ⟨fun _ => LinearEquiv.refl _ _,by intro T _ b v h; exact h,
      by intro T _ b v h; exact h⟩,fun _ _ => rfl⟩
  obtain ⟨⟨s⟩,hs⟩ := B.laws.computes (Products.cube P 0) (spherePair A)
    a A.model.rep d A.model.D hd hv
  exact ⟨a,H,K,d,ha,hd,s,by rw [← ha]; exact hs s⟩

/-- At a point of the chart let R be the linear reading of the
horizontal and vertical components of a covector. Both components
change sign, with no change of normal position. -/
lemma splitCoordinates {M N : Manifold} (x : M) (p : CoT N)
    {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin r) ℝ V)
    (R : Cov N p.proj →ₗ[ℝ] Cov M x × V) (v : V) :
    let q := R p.snd
    let q' := R (SymbolSpec.flip p).snd
    SymbolSpec.flip (⟨x,q.1⟩ : CoT M) = ⟨x,q'.1⟩ ∧ q'.2 = -q.2 ∧
      ∀ i, z e v q'.2 i = (e.repr v i : ℂ) + Complex.I * (e.repr q.2 i : ℂ) := by
  change (SymbolSpec.flip (⟨x,(R p.snd).1⟩ : CoT M) = ⟨x,(R (-p.snd)).1⟩ ∧ _)
  dsimp only [SymbolSpec.flip]
  rw [map_neg]
  refine ⟨rfl,rfl,?_⟩
  intro i
  simp [z]

/-- The difference of two horizontal lifts takes values in the
vertical space. Restriction of a pulled-back base covector to that
space vanishes. -/
lemma liftDifference {W H V : Type} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup V] [Module ℝ V]
    (restrictVertical : W →ₗ[ℝ] V) (fromBase : H →ₗ[ℝ] W)
    (ann : ∀ h, restrictVertical (fromBase h) = 0) (correction : V →ₗ[ℝ] H) :
    let D := fromBase.comp (correction.comp restrictVertical)
    ∀ w, D (D w) = 0 := by
  intro D w
  simp [D,ann]


theorem frame : frameType := by
  intro r
  refine ⟨identify r,?_⟩
  intro P E g A x U hU
  let m := A.model.L.form x
  refine ⟨(m.trans (formsIso U)).trans (identify r),?_,?_,?_⟩
  · intro a n w
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    change m a n (U.symm ∘ U ∘ w) = _
    exact congrArg (m a n) (funext fun i => U.symm_apply_apply (w i))
  · intro a b
    change identify r (formsIso U (m (a,-b))) =
      Vertical.grading r (readForms r (formsIso U (m (a,b))))
    rw [readGrade]
    apply congrArg (identify r)
    funext n
    ext w
    exact congrArg (fun q => q (U.symm ∘ w)) (A.model.L.parity x a b n)
  intro p hp
  subst x
  intro V _ _ e v η hv a
  change identify r (formsIso U (A.model.L.form _ (operator A.model.D p a))) =
    bott e v η (identify r (formsIso U (A.model.L.form _ a)))
  rw [A.model.formula,matchSymbol,← hv]
  exact congrArg (identify r) (transport U _ (KoszulSpec.flat E g _ (E.vector p.val))
    (fun y => hU y _) _)

section
open Products ProductOperator GluingSpec DirectImageStable
variable {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    {A : Data P E g} (S : SplitModel A)

lemma verticalExcision (B : Theory) :
    Function.Bijective (B.r (spherePair A) S.Q S.disk S.rim) := by
  rw [canonicalPull B]
  have bij := ThomIso.Line.excise (spherePair A) S.Q S.disk S.rim S.chart
  constructor
  · intro a b h
    apply (idx S.Q).injective
    apply bij.1
    rw [res_idx,res_idx,h]
  · intro a
    obtain ⟨y,hy⟩ := bij.2 (idx _ a)
    obtain ⟨b,rfl⟩ := (idx S.Q).surjective y
    rw [res_idx] at hy
    exact ⟨b,(idx _).injective hy⟩

def diskGraph : C((relative A).space,(prod P S.Q).space) :=
  ⟨fun p => (KoszulSpec.base E g p,S.disk p),
    (KoszulSpec.base E g).continuous.prodMk S.disk.continuous⟩

lemma diskFaces : Set.MapsTo (diskGraph S) (relative A).sub (prod P S.Q).sub := by
  rintro p (i|i)
  · exact Or.inr (S.rim i)
  · exact Or.inl i

lemma restrictProduct (B : Theory) (v : K S.Q)
    (hv : B.r (spherePair A) S.Q S.disk S.rim v = RelativeKSpec.mk A.model.rep)
    (x : KU P 0) :
    thom A B.e B.r B.m 0 x =
      res (relative A) (prod P S.Q) (diskGraph S) (diskFaces S)
        (boxK P S.Q x (idx S.Q v)) := by
  rw [canonicalPull B] at hv
  unfold thom
  rw [act_zero,← hv,← res_idx]
  conv_lhs =>
    rw [← res_id P x,boxK_nat,res_comp]
  exact res_eq _ _ (fun _ => rfl) _


lemma compareGraphs {C : Set S.Q.space} {hc : IsClosed C} (h : C ⊆ S.joint.sub)
    {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (l : Inside (S.ambient C hc) → Y)
    {a : KU (relative A) 0 →+ Kc Y} {b : KU (S.ambient C hc) 0 →+ Kc Y}
    (ha : ExtendsByZero (relative A) (l ∘ S.insertDisk (hc := hc) h) a)
    (hb : ExtendsByZero (S.ambient C hc) l b) (z : R (prod P S.Q)) :
    a (res (relative A) (prod P S.Q) (diskGraph S) (diskFaces S) z) =
    b (res (S.ambient C hc) (prod P S.Q) S.graph (fun _ i => Or.symm (h i)) z) := by
  let W := S.ambient C hc
  let T := prod P S.Q
  let i := S.insertDisk (hc := hc) h
  have fs : Set.MapsTo S.graph W.sub T.sub := fun _ j => Or.symm (h j)
  obtain ⟨g,s,hg,sg,hs,ha⟩ := ha
  obtain ⟨k,t,hk,sk,ht,hb⟩ := hb
  obtain ⟨u,hu,_⟩ := PeriodicTheory.pairMaps (relative A) T (diskGraph S) (diskFaces S)
  obtain ⟨v,hv,_⟩ := PeriodicTheory.pairMaps W T S.graph fs
  have eq : u.hom.comp g = v.hom.comp k := by
    apply ContinuousMap.ext
    intro w
    by_cases hw : w ∈ Set.range (fun p => (↑(l (i p)) : OnePoint Y))
    · obtain ⟨p,rfl⟩ := hw
      refine ((congrArg u.hom (hg p)).trans (hu p.val)).trans
        (Eq.trans ?_ ((congrArg v.hom (hk (i p))).trans (hv (i p).val)).symm)
      exact congrArg (collapse T.sub T.closed) (Prod.ext (S.covers p.val).symm rfl)
    rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,sg w hw,u.point_eq]
    symm
    by_cases hy : w ∈ Set.range (fun q => (↑(l q) : OnePoint Y))
    · obtain ⟨q,rfl⟩ := hy
      refine (congrArg v.hom (hk q)).trans ((hv q.val).trans ?_)
      apply (spaceModel T).base
      by_cases hq : q.val ∈ S.Q.sub
      · exact Or.inr hq
      left
      change S.horizontal q.val ∈ P.sub
      by_contra hn
      obtain ⟨p,hp,ep⟩ := S.chart.surjOn hq
      have ip : p ∉ (relative A).sub := by
        rintro (j|j)
        · exact hp j
        · apply hn
          rw [← ep,S.covers]
          exact j
      exact hw ⟨⟨p,ip⟩,congrArg (fun q => (↑(l q) : OnePoint Y)) (Subtype.ext ep)⟩
    · exact (congrArg v.hom (sk _ hy)).trans v.point_eq
  apply Subtype.ext
  rw [ha,hb,res_val (relative A) T _ _ u.hom (fun y => (hu y).symm) u.point_eq.symm,
    res_val W T _ _ v.hom (fun y => (hv y).symm) v.point_eq.symm,
    show s = pb g from (BundleGroup.pull g).unique hs (pb_of _),
    show t = pb k from (BundleGroup.pull k).unique ht (pb_of _),pb_comp,pb_comp,eq]

theorem compactProduct : compactProductType := by
  intro P E g A B S
  obtain ⟨v,hv⟩ := (verticalExcision S B).2 (RelativeKSpec.mk A.model.rep)
  refine ⟨v,fun w => ⟨fun hw => (verticalExcision S B).1 (hw.trans hv.symm),
    fun e => e.symm ▸ hv⟩,?_⟩
  intro C hc h Y _ _ _ l _ a b ha hb x
  unfold SplitModel.productAt
  rw [restrictProduct S B v hv,act_zero]
  exact compareGraphs S h l ha hb _
end
end IndexGeometry.GEO12.Reflection

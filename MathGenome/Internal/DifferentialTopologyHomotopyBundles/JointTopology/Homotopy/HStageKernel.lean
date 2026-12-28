import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_12
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberWeak
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HStageKernel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_6

noncomputable section
universe u v
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.UniversalCoefficientsCohomology
open scoped unitInterval
namespace JointTopology.Homotopy.HStageKernel
open Spec HCG HReplacements.Spec HPi.Spec HUniversal.Spec C3_6.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {X Y U V A D : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U] [TopologicalSpace V] [AddCommGroup A] [AddCommGroup D]
  {x : X} {y : Y} {a : U} {d : V} {r : ℕ}

lemma changePull (k : PointedMap X U x a) (φ : A →+ D) (c : cohom A r a) :
    pull k (homologyMap (coefficientMap ℤ A D (red a) φ.toIntLinearMap)
      ((r+1 : ℕ) : ℤ) c) =
    homologyMap (coefficientMap ℤ A D (red x) φ.toIntLinearMap)
      ((r+1 : ℕ) : ℤ) (pull k c) := by
  have comm : coefficientMap ℤ A D (red a) φ.toIntLinearMap ≫ BCellCoh.pull D (chain k) =
      BCellCoh.pull A (chain k) ≫ coefficientMap ℤ A D (red x) φ.toIntLinearMap := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    ext z
    rfl
  have eq := congrArg (fun f => homologyMap f ((r+1 : ℕ) : ℤ)) comm
  rw [homologyMap_comp,homologyMap_comp] at eq
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) c

lemma representative [CWStructure U] [CWStructure V]
    (M : Model A r U) (N : Model D r V) (φ : A →+ D)
    {h : Hure.{u}} (hn : normalized h)
    {c : cohom A r M.point} {e : cohom D r N.point}
    (hc : realizes h M c) (he : realizes h N e) (hr : represents e) :
    ∃ w : PointedMap U V M.point N.point,
      pull w e = homologyMap (coefficientMap ℤ A D (red M.point) φ.toIntLinearMap)
        ((r+1 : ℕ) : ℤ) c ∧
      ∀ z, (N.label (induced r w z)).toAdd = φ (M.label z).toAdd := by
  let := HUniversal.paths M
  let := HUniversal.paths N
  obtain ⟨w,hw⟩ := (hr.1 U M.point M.vertex).1.1
    (homologyMap (coefficientMap ℤ A D (red M.point) φ.toIntLinearMap)
      ((r+1 : ℕ) : ℤ) c)
  refine ⟨w,hw,fun z => ?_⟩
  have t := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ D D
    (chain w) LinearMap.id ((r+1 : ℕ) : ℤ) e (h r U M.point z)
  rw [P202.UniversalCoefficientsCohomology.dualMap_id,LinearMap.id_apply,
    ← hn.1 r U V M.point N.point w z,he] at t
  change evaluation ℤ D _ _ (pull w e) _ = _ at t
  change pull w e = _ at hw
  rw [hw,HUniversal.coeffEval,hc] at t
  exact t.symm

/-- A representing class for the chosen normalization. Relabel the target
by the change of Hurewicz generators, whose inverse is obtained by reversing the change. -/
lemma targetModel (D : Type u) [AddCommGroup D] (r : ℕ)
    {h : Hure.{u}} (hn : normalized h) :
    ∃ (V : Type u) (_ : TopologicalSpace V) (_ : CWStructure V)
      (N : Model D r V) (e : cohom D r N.point), realizes h N e ∧ represents e := by
  obtain ⟨V,t,c,N,_⟩ := C3_5.existence.1 D r
  obtain ⟨k,hk,H⟩ := C3_6.representability.{u}
  obtain ⟨pc,⟨e,he,_,hr⟩,_⟩ := H D r V N
  obtain ⟨m,hm⟩ := C3_6.scale hn hk r N.point
  obtain ⟨n,hn'⟩ := C3_6.scale hk hn r N.point
  have inv (z : D) : n • (m • z) = z := by
    obtain ⟨a,ha⟩ := N.label.surjective (Multiplicative.ofAdd z)
    have eq := he a
    rw [ha] at eq
    change evaluation ℤ D _ _ e _ = z at eq
    have eq' := eq
    rw [hn' a,hm a,map_zsmul,map_zsmul,eq] at eq'
    exact eq'
  let l : Multiplicative D ≃* Multiplicative D :=
    { toFun := fun z => Multiplicative.ofAdd (m • z.toAdd)
      invFun := fun z => Multiplicative.ofAdd (n • z.toAdd)
      left_inv := fun z => congrArg Multiplicative.ofAdd (inv z.toAdd)
      right_inv := fun z => congrArg Multiplicative.ofAdd
        ((smul_comm m n z.toAdd).trans (inv z.toAdd))
      map_mul' := fun z w => congrArg Multiplicative.ofAdd (smul_add m z.toAdd w.toAdd) }
  refine ⟨V,t,c,{N with label := N.label.trans l},e,?_,hr⟩
  intro _ a
  change evaluation ℤ D _ _ e (h r V N.point a) = m • (N.label a).toAdd
  rw [hm,map_zsmul,he]

open HomologySequence ComposableArrows P202Specs.CohomologyPairs

/-- The five consecutive terms centered on relative cohomology. -/
lemma relativeIso {C : Type*} [Category C] [Abelian C]
    {S T : ShortComplex (CochainComplex C ℤ)} (f : S ⟶ T)
    (s : S.ShortExact) (t : T.ShortExact)
    (h : ∀ i, IsIso (homologyMap f.τ₂ i)) [IsIso f.τ₃] (j : ℤ) :
    IsIso (homologyMap f.τ₁ j) := by
  have rel : (ComplexShape.up ℤ).Rel (j-1) j := by change j-1+1 = j; omega
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (composableArrows₅_exact s _ _ rel).δ₀ (composableArrows₅_exact t _ _ rel).δ₀
    (δ₀Functor.map (mapComposableArrows₅ f s t _ _ rel))
    (IsIso.epi_of_iso (homologyMap f.τ₂ (j-1)))
    (inferInstanceAs (IsIso (homologyMap f.τ₃ (j-1)))) (h j)
    (inferInstanceAs (Mono (homologyMap f.τ₃ j)))

lemma liftBij (B : Type v) [CommRing B] [CWStructure X] [CWStructure Y]
    (hd : HStageData.Spec.comparison B D) (hx : x ∈ skeleton X 0) (hy : y ∈ skeleton Y 0)
    (f : PointedMap X Y x y) (hf : HLocalData.Spec.homologyEquivalence B f) (r : ℕ) :
    Function.Bijective (fun z : cohom D r y => pull f z) := by
  let p : P202Specs.RelativeFundamentalClass.boundaryPair X {x} ⟶
      P202Specs.RelativeFundamentalClass.boundaryPair Y {y} :=
    ⟨TopCat.ofHom f.map,by rintro z (hz : z = x); subst z; exact f.point⟩
  have : IsIso p.restrict := by
    refine ⟨TopCat.ofHom (ContinuousMap.const _ (⟨x,rfl⟩ : ↥({x} : Set X))),?_,?_⟩
    · apply TopCat.ext; intro z
      exact @Subsingleton.elim (↥({x} : Set X)) inferInstance _ _
    · apply TopCat.ext; intro z
      exact @Subsingleton.elim (↥({y} : Set Y)) inferInstance _ _
  let q := cochainSequenceMap ℤ D p
  have : IsIso q.τ₃ := inferInstanceAs (IsIso ((ordinaryCochainFunctor ℤ D).map p.restrict.op))
  have iso := relativeIso q
    (shortExact_of_degreewise_shortExact _ (P202.CohomologyPairs.short_exact ℤ D _))
    (shortExact_of_degreewise_shortExact _ (P202.CohomologyPairs.short_exact ℤ D _))
    (hd hx hy f hf) ((r+1 : ℕ) : ℤ)
  exact (ConcreteCategory.bijective_of_isIso (homologyMap q.τ₁ ((r+1 : ℕ) : ℤ)))
open HReplacements (continuous_toK continuous_forgetK)

/-- Follow the classifying homotopy before the image of the original path. -/
lemma concatenate [HCG.Generated X] [HCG.Generated Y] [HCG.Generated U] [HCG.Generated V]
    (f : PointedMap X Y x y) (k : PointedMap X U x a)
    (j : PointedMap Y V y d) (w : PointedMap U V a d)
    (H : ContinuousMap.HomotopyRel (j.comp f).map (w.comp k).map {x}) :
    ∃ (F : PointedMap _ _ (origin k) (origin j))
      (g : PointedMap _ _ (zeroLoop k) (zeroLoop j)),
      (∀ z, proj j (F.map z) = f.map (proj k z)) ∧
      (∀ z (t s : I), (s : ℝ) = 2*t → arc j (F.map z) t = H (s,proj k z)) ∧
      (∀ z (t s : I), (s : ℝ) = 2*t-1 → arc j (F.map z) t = w.map (arc k z s)) ∧
      (∀ z, (forgetK (g.map z)).val = F.map (forgetK z).val) := by
  let p := HFiberWeak.src k.map a
  let L : Total k → HCG.pathSpace V := fun z =>
    forgetK.symm ⟨fun t => H (t,p z), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hl : Continuous L := (HCGMaps.paths L).mpr
    (H.continuous.comp (continuous_snd.prodMk (p.continuous.comp continuous_fst)))
  let R : C(Total k × I,V) := ⟨fun z => w.map (arc k z.1 z.2),
    w.map.continuous.comp (((HFiberWeak.omega k.map a).continuous.comp
      continuous_fst).eval continuous_snd)⟩
  have seam (z) : forgetK (L z) 1 = R (z,0) := by
    change H (1,p z) = w.map (arc k z 0)
    rw [H.apply_one]
    exact congrArg w.map (forgetK (forgetK z).val).property.symm
  obtain ⟨T,_,ht⟩ := HCGMaps.append (⟨L,hl⟩ : C(Total k,HCG.pathSpace V)) R seam
  have first (z) (t s : I) (hs : (s : ℝ) = 2*t) :
      forgetK (T (z,1)) t = H (s,p z) :=
    (ht z 1 t).1 s (by norm_num; exact hs)
  have second (z) (t s : I) (hs : (s : ℝ) = 2*t-1) :
      forgetK (T (z,1)) t = w.map (arc k z s) :=
    (ht z 1 t).2 s (by norm_num; exact hs)
  have start (z) : forgetK (T (z,1)) 0 = j.map (f.map (p z)) :=
    (first z 0 0 (by simp)).trans (H.apply_zero _)
  have finish (z) : forgetK (T (z,1)) 1 = d :=
    (second z 1 1 (by norm_num)).trans
      ((congrArg w.map (show arc k z 1 = a from (forgetK z).property)).trans w.point)
  let J : C(Total k,mappingPath j.map) :=
    ⟨fun z => forgetK.symm ⟨(f.map (p z),T (z,1)),start z⟩,
      continuous_toK (Continuous.subtype_mk ((f.map.continuous.comp p.continuous).prodMk
        (T.continuous.comp (continuous_id.prodMk continuous_const))) _)⟩
  let F : C(Total k,Total j) := ⟨fun z => forgetK.symm ⟨J z,finish z⟩,
    continuous_toK (Continuous.subtype_mk J.continuous _)⟩
  have base : F (origin k) = origin j := by
    refine HFiberWeak.hext j.map d f.point (fun t => ?_)
    rcases le_or_gt (2*(t : ℝ)) 1 with h|h
    · let s : I := ⟨2*t,by constructor <;> linarith [t.property.1]⟩
      exact (first (origin k) t s rfl).trans
        ((H.eq_fst s (show x ∈ ({x} : Set X) from rfl)).trans (j.comp f).point)
    · let s : I := ⟨2*t-1,by constructor <;> linarith [t.property.2]⟩
      exact (second (origin k) t s rfl).trans w.point
  have overBase (z) : proj j (F z) = f.map (proj k z) := rfl
  let G : C(Loops k,Loops j) :=
    ⟨fun z => forgetK.symm ⟨F (forgetK z).val,
      (overBase _).trans ((congrArg f.map (show proj k (forgetK z).val = x from
        (forgetK z).property)).trans f.point)⟩,
      continuous_toK (Continuous.subtype_mk (F.continuous.comp
        (continuous_subtype_val.comp continuous_forgetK)) _)⟩
  exact ⟨⟨F,base⟩,⟨G,forgetK.injective (Subtype.ext base)⟩,overBase,first,second,fun _ => rfl⟩
open C1_2.Spec

abbrev LP (a : U) := P ({a} : Set U) ⟨a,rfl⟩
abbrev lp (a : U) : LP a := base ({a} : Set U) ⟨a,rfl⟩

def readLoop (k : PointedMap X U x a) : PointedMap _ _ (zeroLoop k) (lp a) := by
  have h (z : Loops k) : arc k (forgetK z).val ∈ pathsTo ({a} : Set U) ⟨a,rfl⟩ := by
    constructor
    · exact (forgetK (forgetK (forgetK z).val).val).property.trans
        ((congrArg k.map (show proj k (forgetK z).val = x from (forgetK z).property)).trans k.point)
    · exact (forgetK (forgetK z).val).property
  exact ⟨⟨fun z => forgetK.symm ⟨arc k (forgetK z).val,h z⟩,
    continuous_toK (Continuous.subtype_mk ((HFiberWeak.omega k.map a).continuous.comp
      (continuous_subtype_val.comp continuous_forgetK)) _)⟩,rfl⟩

def putLoop (k : PointedMap X U x a) : PointedMap _ _ (lp a) (zeroLoop k) := by
  let L : C(LP a,mappingPath k.map) := ⟨fun z => forgetK.symm
      ⟨(x,forgetK.symm (forgetK z).val),(forgetK z).property.1.trans k.point.symm⟩,
    continuous_toK (Continuous.subtype_mk (continuous_const.prodMk
      (continuous_toK (continuous_subtype_val.comp continuous_forgetK))) _)⟩
  let F : C(LP a,Total k) := ⟨fun z => forgetK.symm ⟨L z,(forgetK z).property.2⟩,
    continuous_toK (Continuous.subtype_mk L.continuous _)⟩
  exact ⟨⟨fun z => forgetK.symm ⟨F z,rfl⟩,
    continuous_toK (Continuous.subtype_mk F.continuous _)⟩,rfl⟩

lemma readBij (k : PointedMap X U x a) (n : ℕ) :
    Function.Bijective (induced n (readLoop k)) := by
  have left : (putLoop k).comp (readLoop k) = PointedMap.id (zeroLoop k) := by
    have eq : ((putLoop k).comp (readLoop k)).map = (PointedMap.id (zeroLoop k)).map := by
      apply ContinuousMap.ext
      intro z
      exact forgetK.injective (Subtype.ext (HFiberWeak.hext k.map a
        (show proj k (forgetK z).val = x from (forgetK z).property).symm (fun _ => rfl)))
    exact (show ∀ p q : PointedMap _ _ (zeroLoop k) (zeroLoop k), p.map = q.map → p = q from
      by rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl) _ _ eq
  have right : (readLoop k).comp (putLoop k) = PointedMap.id (lp a) := rfl
  have comp := C1_1.maps.{u,u,u}.2.1
  have l := comp.2 n _ _ _ _ _ _ (readLoop k) (putLoop k)
  have s := comp.2 n _ _ _ _ _ _ (putLoop k) (readLoop k)
  rw [left,comp.1] at l
  rw [right,comp.1] at s
  exact Function.bijective_iff_has_inverse.mpr ⟨induced n (putLoop k),
    fun z => DFunLike.congr_fun l.symm z,fun z => DFunLike.congr_fun s.symm z⟩

/-- Apply the relative cube adjunction to the pair consisting of U and its basepoint. -/
lemma shift (a : U) (n : ℕ) :
    ∃ e : positivePi (n+1) U a ≃* positivePi n (LP a) (lp a),
      ∀ c : CubeMap (n+2) a, e (cubeClass c) =
        cubeClass (C1_2.curry (C1_2.restrictCube (⟨a,rfl⟩ : ↥({a} : Set U)) c)) := by
  let S : Set U := {a}
  let b : S := ⟨a,rfl⟩
  have sub (i : ℕ) : Subsingleton (positivePi i S b) := by
    have : Subsingleton S := inferInstanceAs (Subsingleton ↥({a} : Set U))
    constructor
    intro x y
    obtain ⟨c,rfl⟩ := P202.Topology.cubeClass_surjective x
    obtain ⟨d,rfl⟩ := P202.Topology.cubeClass_surjective y
    exact congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))
  obtain ⟨G,law,h0,_,e,_,_,he,_⟩ := C1_2.groups U S b n
  let := G
  obtain ⟨j,hj⟩ := (C1_2.inclusion U S b).2 n G law
  have bij : Function.Bijective j := by
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      intro z hz
      obtain ⟨t,rfl⟩ := ((C1_4.exactGroups U S b (n+1)).2.1 j hj z).mpr (hz.trans h0.symm)
      rw [(sub (n+1)).elim t 1,map_one]
    · intro z
      exact ((C1_4.exactGroups U S b n).2.2 j hj z).mpr ((sub n).elim _ _)
  refine ⟨(MulEquiv.ofBijective j bij).trans e,fun c => ?_⟩
  change e (j (cubeClass c)) = _
  obtain ⟨r,hr,h⟩ := hj c
  obtain ⟨q,hq,eq⟩ := he r
  rw [h,eq]
  exact congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun z =>
    C1_2.path_ext fun t => (hq z t).trans (hr (z,t))))

lemma loopLabel (k : PointedMap X U x a)
    (L : positivePi (r+2) U a ≃* Multiplicative A) :
    ∃ l, labelled k L l := by
  obtain ⟨e,he⟩ := shift a (r+1)
  let i := MulEquiv.ofBijective _ (readBij k (r+1))
  refine ⟨(i.trans e.symm).trans L, fun b => ?_⟩
  obtain ⟨c,hc⟩ := P202.Topology.cubeClass_surjective (e.symm (i (cubeClass b)))
  have eq := he c
  rw [hc,e.apply_symm_apply] at eq
  let q := cubeMap (readLoop k) b
  let c' := C1_4.assemble (y := a) (C1_2.uncurry q).val
    (fun z hz => hz.elim ((C1_2.uncurry q).property.1 z) (fun h =>
      (C1_2.uncurry q).property.2 h))
  have ec : cubeClass c = cubeClass c' := by
    have inj := e.injective
    apply inj
    rw [he,he,← eq]
    change cubeClass q = _
    apply congrArg cubeClass
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    apply C1_2.path_ext
    intro t
    change _ = (C1_2.uncurry q).val (C1_4.splitCube (snoc (z,t)))
    rw [C1_4.split_join]
    rfl
  refine ⟨c',fun z t => ?_,?_⟩
  · change (C1_2.uncurry q).val (C1_4.splitCube (snoc (z,t))) = _
    rw [C1_4.split_join]
    rfl
  · rw [← ec,hc]; rfl

lemma labelFormula (k : PointedMap X U x a)
    (L : positivePi (r+2) U a ≃* Multiplicative A)
    {l} (hl : labelled k L l) (b : CubeMap (r+2) (zeroLoop k))
    (c : CubeMap (r+3) a)
    (hc : ∀ z t, c.val (snoc (z,t)) = arc k (forgetK (b.val z)).val t) :
    L (cubeClass c) = l (cubeClass b) := by
  obtain ⟨c',hc',h⟩ := hl b
  have eq : c = c' := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    rw [← C1_4.join_split p]
    exact (hc _ _).trans (hc' _ _).symm
  exact eq ▸ h

/-- At the basepoint the inserted path is constant. Multiplication along
the last cube coordinate removes it without changing the class. -/
lemma loopMap (f : PointedMap X Y x y) (k : PointedMap X U x a)
    (j : PointedMap Y V y d) (w : PointedMap U V a d)
    (L : positivePi (r+2) U a ≃* Multiplicative A)
    (M : positivePi (r+2) V d ≃* Multiplicative D) (φ : A →+ D)
    (hw : ∀ z, (M (induced (r+2) w z)).toAdd = φ (L z).toAdd)
    (H : ContinuousMap.HomotopyRel (j.comp f).map (w.comp k).map {x})
    (F : PointedMap _ _ (origin k) (origin j))
    (g : PointedMap _ _ (zeroLoop k) (zeroLoop j))
    (first : ∀ z (t s : I), (s : ℝ) = 2*t → arc j (F.map z) t = H (s,proj k z))
    (second : ∀ z (t s : I), (s : ℝ) = 2*t-1 → arc j (F.map z) t = w.map (arc k z s))
    (hg : ∀ z, (forgetK (g.map z)).val = F.map (forgetK z).val)
    {l m} (hl : labelled k L l) (hm : labelled j M m) :
    ∀ z, (m (induced (r+1) g z)).toAdd = φ (l z).toAdd := by
  intro z
  obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective z
  obtain ⟨c,hc,eq⟩ := hl b
  let v := GenLoop.transAt (Fin.last (r+2)) GenLoop.const (cubeMap w c)
  have ev (z : UnitCube (r+2)) (t : I) :
      v.val (snoc (z,t)) = arc j (forgetK ((cubeMap g b).val z)).val t := by
    change (if ((snoc (z,t)) (Fin.last (r+2)) : ℝ) ≤ 1/2 then d
      else w.map (c.val (Function.update (snoc (z,t)) (Fin.last (r+2))
        (Set.projIcc 0 1 zero_le_one (2 * snoc (z,t) (Fin.last (r+2)) - 1))))) =
      arc j (forgetK (g.map (b.val z))).val t
    rw [hg]
    simp only [snoc,Fin.snoc_last,Fin.update_snoc_last]
    split_ifs with ht
    · let s : I := ⟨2*t,by constructor <;> linarith [t.property.1]⟩
      rw [first _ _ s rfl,show proj k (forgetK (b.val z)).val = x from
        (forgetK (b.val z)).property,H.eq_fst s (Set.mem_singleton x)]
      exact (j.comp f).point.symm
    · let s : I := ⟨2*t-1,by constructor <;> linarith [t.property.2]⟩
      rw [second _ _ s rfl,← hc]
      have e : Set.projIcc 0 1 zero_le_one (2*(t : ℝ)-1) = s := Set.projIcc_val zero_le_one s
      rw [e]
      rfl
  have t := labelFormula j M hm (cubeMap g b) v ev
  unfold v at t
  rw [(C1_1.operations.1 (r+2) V d).1,(C1_1.operations.1 (r+2) V d).2.1,one_mul] at t
  rw [← eq]
  change (m (cubeClass (cubeMap g b))).toAdd = _
  rw [← t]
  exact hw (cubeClass c)

lemma connectedLoops (k : PointedMap X U x a) (hs : Subsingleton (positivePi 0 U a)) :
    PathConnectedSpace (Loops k) := by
  have ss : Subsingleton (Pi1 U a) := (oneEquiv a).symm.injective.subsingleton
  refine ⟨⟨zeroLoop k⟩,fun z w => ?_⟩
  let p (v : Loops k) : Path a a :=
    ⟨(forgetK ((readLoop k).map v)).val,(forgetK ((readLoop k).map v)).property.1,
      (forgetK ((readLoop k).map v)).property.2⟩
  obtain ⟨H⟩ : (p z).Homotopic (p w) := Quotient.exact
    (show Path.Homotopic.Quotient.mk (p z) = Path.Homotopic.Quotient.mk (p w) from
      congrArg pathClass (ss.elim (loopClass (p z)) (loopClass (p w))))
  let L : C(I,LP a) := ⟨fun t => forgetK.symm ⟨(H.eval t).toContinuousMap,
    (H.eval t).source,(H.eval t).target⟩,
    (HCGMaps.constrained _ _).mpr H.continuous⟩
  refine ⟨⟨(putLoop k).map.comp L,?_,?_⟩⟩
  · exact forgetK.injective (Subtype.ext (HFiberWeak.hext k.map a
      (show proj k (forgetK z).val = x from (forgetK z).property).symm (H.apply_zero)))
  · exact forgetK.injective (Subtype.ext (HFiberWeak.hext k.map a
      (show proj k (forgetK w).val = x from (forgetK w).property).symm (H.apply_one)))

/-- Reverse each path, append the moving initial point, and reverse back. -/
lemma sourceLifts [HCG.Generated X] [HCG.Generated U] (k : PointedMap X U x a) :
    C1_5.Spec.IsHurewiczFibration.{u,u,u} (HFiberWeak.src k.map a) := by
  intro Z _ _ h b seam
  let q : C(Z × I,X) := ⟨_, h.continuous.comp (HCGMaps.product Z I)⟩
  let L : Z → HCG.pathSpace U := fun z =>
    forgetK.symm ⟨fun t => arc k (b z) (unitInterval.symm t),by fun_prop⟩
  have hl : Continuous L := (HCGMaps.paths L).mpr
    (((HFiberWeak.omega k.map a).continuous.comp (b.continuous.comp continuous_fst)).eval
      (by fun_prop))
  have start (z) : forgetK (L z) 1 = k.map (q (z,0)) := by
    change arc k (b z) (unitInterval.symm 1) = _
    rw [unitInterval.symm_one]
    exact (forgetK (forgetK (b z)).val).property.trans (congrArg k.map (seam z))
  obtain ⟨T,t0,ht⟩ := HCGMaps.append (⟨L,hl⟩ : C(Z,HCG.pathSpace U)) (k.map.comp q) start
  let := HCGMaps.generatedProduct Z I
  let R : Z × I → HCG.pathSpace U := fun z =>
    forgetK.symm ⟨fun t => forgetK (T z) (unitInterval.symm t),by fun_prop⟩
  have hr : Continuous R := (HCGMaps.paths R).mpr
    ((HReplacements.continuous_forgetK.comp (T.continuous.comp continuous_fst)).eval
      (by fun_prop))
  have init (z : Z × I) : forgetK (R z) 0 = k.map (q z) := by
    change forgetK (T z) (unitInterval.symm 0) = _
    rw [unitInterval.symm_zero]
    exact (ht z.1 z.2 1).2 z.2 (by simp)
  have finish (z : Z × I) : forgetK (R z) 1 = a := by
    change forgetK (T z) (unitInterval.symm 1) = _
    rw [unitInterval.symm_one]
    refine ((ht z.1 z.2 0).1 0 (by simp)).trans ?_
    change arc k (b z.1) (unitInterval.symm 0) = a
    rw [unitInterval.symm_zero]
    exact (forgetK (b z.1)).property
  let J : C(Z × I,mappingPath k.map) :=
    ⟨fun z => forgetK.symm ⟨(q z,R z),init z⟩,
      continuous_toK (Continuous.subtype_mk (q.continuous.prodMk hr) _)⟩
  let F : C(Z × I,Total k) := ⟨fun z => forgetK.symm ⟨J z,finish z⟩,
    continuous_toK (Continuous.subtype_mk J.continuous _)⟩
  refine ⟨⟨_,F.continuous.comp continuous_forgetK⟩,fun z => ?_, fun z t => rfl⟩
  refine HFiberWeak.hext k.map a (seam z).symm (fun t => ?_)
  change forgetK (T (z,0)) (unitInterval.symm t) = _
  rw [t0]
  change arc k (b z) (unitInterval.symm (unitInterval.symm t)) = _
  rw [unitInterval.symm_symm]
  rfl

open private approximate from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_11
lemma loopApprox (k : PointedMap X U x a)
    (van : ∀ i, i ≠ r+2 → Subsingleton (positivePi i U a))
    (l : positivePi (r+1) (Loops k) (zeroLoop k) ≃* Multiplicative A) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : CWStructure W)
      (M : Model A (r+1) W) (i : PointedMap W _ M.point (zeroLoop k)),
      weakEquivalence i.map ∧ ∀ z, l (induced (r+1) i z) = M.label z := by
  have pc := connectedLoops k (van 0 (by omega))
  have trivial (s) (hs : s ≠ r+1) :
      Subsingleton (positivePi s (Loops k) (zeroLoop k)) := by
    obtain ⟨e,_⟩ := shift a s
    have := van (s+1) (by omega)
    exact (e.symm.injective.comp (readBij k s).injective).subsingleton
  obtain ⟨_,_,e,W,t,c,M,i,hi,eq⟩ := approximate (zeroLoop k) (zeroLoop k)
    (r+1) pc trivial (MulEquiv.refl _)
  let N : Model A (r+1) W := ⟨M.point,M.vertex,M.connected,(M.label.trans e.symm).trans l,M.vanishes⟩
  refine ⟨W,t,c,N,i,hi,fun z => ?_⟩
  change _ = l (e.symm (M.label z))
  rw [← eq,e.symm_apply_apply]

/-- Lift to the labelled CW model and read off the label by based homotopy invariance. -/
lemma approximateMap (k : PointedMap X U x a) (j : PointedMap Y V y d)
    (g : PointedMap _ _ (zeroLoop k) (zeroLoop j))
    (hu : ∀ i, i ≠ r+2 → Subsingleton (positivePi i U a))
    (hv : ∀ i, i ≠ r+2 → Subsingleton (positivePi i V d))
    (l : positivePi (r+1) (Loops k) (zeroLoop k) ≃* Multiplicative A)
    (m : positivePi (r+1) (Loops j) (zeroLoop j) ≃* Multiplicative D)
    (φ : A →+ D) (ht : ∀ z, (m (induced (r+1) g z)).toAdd = φ (l z).toAdd) :
    approximated k j g l m φ := by
  obtain ⟨W,tw,cw,M,i,hi,li⟩ := loopApprox k hu l
  obtain ⟨Z,tz,cz,N,p,hp,mp⟩ := loopApprox j hv m
  obtain ⟨S,hS⟩ := P202.Topology.CellularApproximation.exists_vertexSubcomplex _ M.vertex
  have pt (z : S) : z.val = M.point := hS.le z.property
  obtain ⟨v,hv,H⟩ := HWeakLift.lift p.map hp W S (g.comp i).map
    (ContinuousMap.const S N.point) (fun z => p.point.trans
      ((g.comp i).point.symm.trans (congrArg (g.comp i).map (pt z).symm)))
  rw [hS] at H
  let w : PointedMap W Z M.point N.point :=
    ⟨v,hv ⟨M.point,by rw [hS]; exact Set.mem_singleton _⟩⟩
  refine ⟨W,Z,tw,tz,cw,cz,M,N,i,p,w,hi,hp,li,mp,H.symm,fun z => ?_⟩
  have eq := C1_1.maps.{u,u,u}.2.2 (r+1) _ _ _ _ (p.comp w) (g.comp i) H.symm
  rw [C1_1.maps.{u,u,u}.2.1.2,C1_1.maps.{u,u,u}.2.1.2] at eq
  rw [← mp,← li]
  exact (congrArg (fun t => (m t).toAdd) (DFunLike.congr_fun eq z)).trans (ht _)

open private tensor from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HBChange
open private all_iff change_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakStage

/-- Change scalars on the integral chain homotopy equivalence, then detect
the quasi-isomorphism after restriction to the integers. -/
lemma weakIso (B : Type v) [CommRing B] [Generated X] [Generated Y] (f : C(X,Y))
    (h : weakEquivalence f) : HWeakStage.Spec.equivalence B (TopCat.ofHom f) := by
  apply (all_iff B B (TopCat.ofHom f)).mpr
  apply (change_iff B B (TopCat.ofHom f)).mp
  exact tensor ℤ B (TopCat.ofHom f) (C2_4.weakHomology.{u,v} f h).1

open HWeakStage.Spec HInfiniteSerre

lemma fiberHomology (B : Type v) [CommRing B] (k : PointedMap X U x a)
    (j : PointedMap Y V y d) (g : PointedMap _ _ (zeroLoop k) (zeroLoop j))
    (l : positivePi (r+1) (Loops k) (zeroLoop k) ≃* Multiplicative A)
    (m : positivePi (r+1) (Loops j) (zeroLoop j) ≃* Multiplicative D)
    (φ : A →+ D) (hem : HStageData.Spec.emComparison B r φ)
    (ha : approximated k j g l m φ) : equivalence B (TopCat.ofHom g.map) := by
  obtain ⟨W,Z,tw,tz,cw,cz,M,N,i,p,w,hi,hp,_,_,⟨H⟩,hw⟩ := ha
  let := C1_6.cwGenerated W
  let := C1_6.cwGenerated Z
  intro q
  let E := P202Specs.SingularChains.homologyFunctor B B q
  have wi : IsIso (E.map (TopCat.ofHom i.map)) := weakIso B i.map hi q
  have wp : IsIso (E.map (TopCat.ofHom p.map)) := weakIso B p.map hp q
  have ww : IsIso (E.map (TopCat.ofHom w.map)) := hem M N w hw q
  have h : TopCat.Homotopy (TopCat.ofHom w.map ≫ TopCat.ofHom p.map)
      (TopCat.ofHom i.map ≫ TopCat.ofHom g.map) := H.toHomotopy
  have eq := (P202.PrismHomotopy.homology B B h q).1
  change E.map _ = E.map _ at eq
  rw [Functor.map_comp,Functor.map_comp] at eq
  change IsIso (E.map (TopCat.ofHom g.map))
  have : IsIso (E.map (TopCat.ofHom i.map) ≫ E.map (TopCat.ofHom g.map)) := by
    rw [← eq]
    infer_instance
  exact IsIso.of_isIso_comp_left (E.map (TopCat.ofHom i.map)) _

def fib [HCG.Generated X] [HCG.Generated U] [CWStructure X]
    (k : PointedMap X U x a) : Fibration where
  E := TopCat.of (Total k)
  B := TopCat.of X
  s := HFiberWeak.src k.map a
  serre := HKClass.serre (sourceLifts k)

lemma totalHomology (B : Type v) [CommRing B]
    [HCG.Generated X] [HCG.Generated Y] [HCG.Generated U] [HCG.Generated V]
    [CWStructure X] [CWStructure Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : PointedMap X Y x y) (hf : HLocalData.Spec.homologyEquivalence B f)
    (k : PointedMap X U x a) (j : PointedMap Y V y d)
    (F : PointedMap _ _ (origin k) (origin j))
    (g : PointedMap _ _ (zeroLoop k) (zeroLoop j))
    (hF : ∀ z, proj j (F.map z) = f.map (proj k z))
    (hg : ∀ z, (forgetK (g.map z)).val = F.map (forgetK z).val)
    (he : equivalence B (TopCat.ofHom g.map)) :
    equivalence B (TopCat.ofHom F.map) := by
  let s : Square (fib k) (fib j) := ⟨F.map,f.map,hF⟩
  have base : s.b x = y := f.point
  have h : ∃ G : C(HFiberWeak.Spec.Fiber (fib k).s x,HFiberWeak.Spec.Fiber (fib j).s (s.b x)),
      (∀ z, (forgetK (G z)).val = s.e (forgetK z).val) ∧ equivalence B (TopCat.ofHom G) := by
    rw [base]
    exact ⟨g.map,hg,he⟩
  obtain ⟨G,hG,hiso⟩ := h
  exact HWeakStage.comparison B s (inferInstanceAs (SimplyConnectedSpace X))
    (inferInstanceAs (SimplyConnectedSpace Y)) hf x G hG hiso

theorem stageKernel : Spec.stageKernel.{u,v} := by
  intro B _ r A D _ _ φ hem hd X Y U _ _ _ _ _ _ _ _ x y hx hy f hf M h c hn hc _ k image
  have bij := liftBij B hd hx hy f hf (r+2)
  obtain ⟨b,hb⟩ := bij.surjective image
  refine ⟨b,hb,fun b' h' => bij.injective (h'.trans hb.symm),?_⟩
  obtain ⟨V,t,cw,N,e,he,hr⟩ := targetModel D (r+2) hn
  obtain ⟨w,hw,label⟩ := representative M N φ hn hc he hr
  obtain ⟨j,hj⟩ := (hr.1 Y y hy).1.1 b
  refine ⟨V,t,cw,N,e,w,j,he,hr,hj,label,?_⟩
  have eq : pull (j.comp f) e = pull (w.comp k) e := by
    change pull j e = b at hj
    rw [C3_6.pull_comp,C3_6.pull_comp,hj,hw,changePull]
    exact hb
  obtain ⟨H⟩ := ((hr.1 X x hx).1.2 _ _).mp eq
  let := C1_6.cwGenerated X
  let := C1_6.cwGenerated Y
  let := C1_6.cwGenerated U
  let := C1_6.cwGenerated V
  obtain ⟨F,g,hF,first,second,hg⟩ := concatenate f k j w H
  obtain ⟨l,hl⟩ := loopLabel k M.label
  obtain ⟨m,hm⟩ := loopLabel j N.label
  have ht := loopMap f k j w M.label N.label φ label H F g first second hg hl hm
  refine ⟨H,F,g,l,m,hF,first,second,hg,hl,hm,ht,?_⟩
  have ha := approximateMap k j g M.vanishes N.vanishes l m φ ht
  have wi := fiberHomology B k j g l m φ hem ha
  exact ⟨ha,wi,totalHomology B f hf k j F g hF hg wi⟩

end JointTopology.Homotopy.HStageKernel

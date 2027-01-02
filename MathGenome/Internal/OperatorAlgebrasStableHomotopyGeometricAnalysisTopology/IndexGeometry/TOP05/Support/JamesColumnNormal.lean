import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Geometry.Manifold.Instances.Sphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnNormal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnGeometry
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import Mathlib.Algebra.Homology.HomologySequenceLemmas

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open OrdinarySpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Normal
abbrev oneChain (d : ℤ) := (single (ModuleCat.{0} ℤ) (.down ℤ) d).obj (ModuleCat.of ℤ ℤ)
abbrev dualOne (d : ℤ) (G : Type) [AddCommGroup G] := (contra G).obj (op (oneChain d))

variable (d : ℤ) (G : Type) [AddCommGroup G]

lemma dualZero (i j : ℤ) : (dualOne d G).d i j = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro x
  change (show (oneChain d).X i →ₗ[ℤ] G from a) 0 = 0
  exact map_zero _

def dualIso (i : ℤ) : (dualOne d G).homology i ≅ (dualOne d G).X i :=
  ((dualOne d G).isoHomologyπ _ i rfl (dualZero d G _ _)).symm ≪≫
    (dualOne d G).iCyclesIso i _ rfl (dualZero d G _ _)

lemma dualIso_apply (i : ℤ) (x : (dualOne d G).cycles i) :
    (dualIso d G i).hom ((dualOne d G).homologyπ i x) = (dualOne d G).iCycles i x := by
  change ((dualOne d G).homologyπ i ≫ (dualIso d G i).hom) x = _
  simp [dualIso]

def unitIso : (oneChain d).X d ≅ ModuleCat.of ℤ ℤ :=
  singleObjXSelf (.down ℤ) d _

def evalOne : (dualOne d G).X d ≃+ G :=
  ((LinearEquiv.arrowCongr (unitIso d).toLinearEquiv
    (LinearEquiv.refl ℤ G)).trans (LinearMap.ringLmapEquivSelf ℤ ℤ G)).toAddEquiv

lemma dualVanish (i : ℤ) (hi : i ≠ d) : Subsingleton ((dualOne d G).homology i) := by
  have h := isZero_single_obj_X (.down ℤ) d (ModuleCat.of ℤ ℤ) i hi
  have : Subsingleton ((oneChain d).X i) := ModuleCat.isZero_iff_subsingleton.mp h
  have : Subsingleton ((dualOne d G).X i) := by
    change Subsingleton ((oneChain d).X i →ₗ[ℤ] G)
    infer_instance
  exact (dualIso d G i).toLinearEquiv.injective.subsingleton

variable {n k : ℕ} (b : Shape n k)
abbrev Orientation := HomotopyEquiv (oneChain (modelDegree b)) (modelChains b)

def pullIso (e : Orientation b) (i : ℤ) :
    modelH b G i ≅ (dualOne (modelDegree b) G).homology i := by
  haveI := (Ordinary.isoOfEquiv e G).2
  exact asIso (homologyMap ((contra G).map e.hom.op) i)

lemma vanish (e : Orientation b) (i : ℤ) (hi : i ≠ modelDegree b) :
    Subsingleton (modelH b G i) := by
  have := dualVanish (modelDegree b) G i hi
  exact (pullIso G b e i).toLinearEquiv.injective.subsingleton

/-- Use the image of the unit cycle for every coefficient group. The two naturality squares for cycles and homology give the formula on representatives. -/
lemma generator (e : Orientation b) :
    ∃ z : (modelChains b).cycles (modelDegree b), UniversalEvaluation b z := by
  let j := modelDegree b
  let u := (unitIso j).inv (1 : ℤ)
  let c := (oneChain j).iCyclesIso j _ rfl (by rfl)
  let x := c.inv u
  have hx : (oneChain j).iCycles j x = u := congrArg (fun f => f u) c.inv_hom_id
  refine ⟨cyclesMap e.hom j x, ?_⟩
  intro A _
  let f := (contra A).map e.hom.op
  refine ⟨((pullIso A b e j ≪≫ dualIso j A j).toLinearEquiv.toAddEquiv).trans (evalOne j A), ?_⟩
  intro a
  change evalOne j A ((dualIso j A j).hom (homologyMap f j ((modelDual b A).homologyπ j a))) = _
  have ha : homologyMap f j ((modelDual b A).homologyπ j a) =
      (dualOne j A).homologyπ j (cyclesMap f j a) :=
    congrArg (fun g => g a) (homologyπ_naturality f j)
  have hb : (dualOne j A).iCycles j (cyclesMap f j a) = f.f j ((modelDual b A).iCycles j a) :=
    congrArg (fun g => g a) (cyclesMap_i f j)
  have hz : (modelChains b).iCycles j (cyclesMap e.hom j x) = e.hom.f j u := by
    rw [← hx]
    exact congrArg (fun g => g x) (cyclesMap_i e.hom j)
  rw [ha, dualIso_apply, hb, hz]
  rfl

open P202Specs.RelativeSingularChains (ordinary relativeMap relativeFunctor Pair)
open P202Specs.RelativeFundamentalClass.Triple
open P202.RelativeFundamentalClass.Triple

lemma projectiveModel (q : ℤ) : Projective ((modelChains b).X q) := by
  let S := ShortComplex.cokernelSequence (relativeMap sing (modelInclusion b))
  obtain ⟨r,hr⟩ := P202.ThomClass.relative_map_ordinary_split ℤ (modelInclusion b)
    Subtype.val_injective (fun _ => Iff.rfl) q
  let T := S.map (HomologicalComplex.eval _ _ q)
  let σ : T.Splitting := ShortComplex.Splitting.ofExactOfRetraction T
    ((ShortComplex.cokernelSequence_exact _).map (HomologicalComplex.eval _ _ q)) r hr
    (by change Epi ((HomologicalComplex.eval _ _ q).map (cokernel.π (relativeMap sing (modelInclusion b))))
        infer_instance)
  have := P202.CohomologyExcisionMV.relative_ordinary_free ℤ (modelPair b) q
  exact @Retract.projective _ _ T.X₃ T.X₂ ⟨σ.s,T.g,σ.s_g⟩
    (ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ ((ordinary ℤ ℤ (modelPair b)).X q)))

lemma boundedModel : P202Specs.FreeChainDual.BoundedBelow (modelChains b) := by
  refine ⟨0,fun q hq => ?_⟩
  exact IsZero.of_epi ((cokernel.π (relativeMap sing (modelInclusion b))).f q)
    (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (modelPair b) q hq).1

abbrev euclid (d : ℕ) := ordinary ℤ ℤ (P202Specs.ThomClass.modelPair.{0} d)

lemma orientationOfComparison (m : ℕ) (hd : modelDegree b = ((m+1 : ℕ) : ℤ))
    (compare : ∀ i, (modelChains b).homology i ≅ (euclid (m+1)).homology i) :
    Nonempty (Orientation b) := by
  have := projectiveModel b
  have : Projective (ModuleCat.of ℤ ℤ) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ ℤ)
  unfold Orientation oneChain
  rw [hd]
  apply P202.ThomClass.homotopyEquiv_single_of_homology_concentrated ℤ _ (boundedModel b)
    _ _ (compare _ ≪≫ P202.ThomClass.modelHomologySelfIso ℤ m ≪≫
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso)
  exact fun i hi => (compare i).isZero_iff.mpr (P202.ThomClass.modelHomology_isZero ℤ m i hi)

def star : Set (M b) := {v | v.1 ≠ 0}

/-- Replace the punctured normal locus by B relative to fat labels, using the triple (M,B,F) and the actual cokernel sequence. -/
def compareTriple (B : Set (M b)) (hF : F b ⊆ B) (hs : star b ⊆ B)
    (h : QuasiIso (relativeMap sing (show modelStarPair b ⟶ subspacePair (F b) B from
      ⟨TopCat.ofHom ⟨fun v => ⟨v.val,hs v.property⟩, continuous_subtype_val.subtype_mk _⟩,
       fun _ hv => hv⟩))) (i : ℤ) :
    (modelChains b).homology i ≅ (ordinary ℤ ℤ ⟨TopCat.of (M b),B⟩).homology i := by
  let j : modelStarPair b ⟶ subspacePair (F b) B :=
    ⟨TopCat.ofHom ⟨fun v => ⟨v.val,hs v.property⟩, continuous_subtype_val.subtype_mk _⟩,
      fun _ hv => hv⟩
  let S := ShortComplex.cokernelSequence (relativeMap sing (modelInclusion b))
  let T := tripleSequence sing hF
  have eq : relativeMap sing (modelInclusion b) = relativeMap sing j ≫ T.f := by
    change (relativeFunctor sing).map _ = (relativeFunctor sing).map j ≫
      (relativeFunctor sing).map (tripleInclusion (F b) B)
    rw [← Functor.map_comp]
    rfl
  let φ : S ⟶ T := ShortComplex.Hom.mk (relativeMap sing j) (𝟙 _)
    (cokernel.desc _ T.g (by rw [eq,Category.assoc,T.zero,comp_zero]))
    (by rw [Category.comp_id]; exact eq.symm) (by rw [Category.id_comp]; exact (cokernel.π_desc _ _ _).symm)
  have hS : S.ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro q
    obtain ⟨r,hr⟩ := P202.ThomClass.relative_map_ordinary_split ℤ (modelInclusion b)
      Subtype.val_injective (fun _ => Iff.rfl) q
    exact (ShortComplex.Splitting.ofExactOfRetraction _
      ((ShortComplex.cokernelSequence_exact _).map (HomologicalComplex.eval _ _ q)) r hr
      (by change Epi ((HomologicalComplex.eval _ _ q).map (cokernel.π (relativeMap sing (modelInclusion b))))
          infer_instance)).shortExact
  haveI := HomologySequence.quasiIso_τ₃ φ hS (triple_shortExact sing hF) h
    (by change QuasiIso (𝟙 S.X₂); infer_instance)
  exact asIso (homologyMap φ.τ₃ i)
open Topology Relative.Shrink
open scoped unitInterval
local instance : T2Space S := inferInstanceAs (T2Space (P202.Cellular.Sphere 2))
abbrev E (r : ℕ) := EuclideanSpace ℝ (Fin r)
def labelChart : {x : S // x ≠ S.point} ≃ₜ E 1 := by
  letI : Fact (Module.finrank ℝ (E 2) = 1+1) := ⟨by simp [E]⟩
  let v : Metric.sphere (0 : E 2) 1 := S.point
  have e := (stereographic' 1 v).toHomeomorphSourceTarget
  rw [stereographic'_source, stereographic'_target] at e
  exact e.trans (Homeomorph.Set.univ _)

def localChart : ↥((F b)ᶜ : Set (M b)) ≃ₜ b.Normal × (Fin n → E 1) where
  toFun x := (x.val.1, fun i => labelChart ⟨x.val.2 i,fun h => x.property ⟨i,h⟩⟩)
  invFun y := ⟨(y.1, fun i => (labelChart.symm (y.2 i)).val), by
    rintro ⟨i,h⟩
    exact (labelChart.symm (y.2 i)).property h⟩
  left_inv x := by simp
  right_inv y := by simp
  continuous_toFun := by
    apply Continuous.prodMk continuous_subtype_val.fst
    apply continuous_pi
    intro i
    exact labelChart.continuous.comp (((continuous_apply i).comp
      continuous_subtype_val.snd).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk continuous_fst
    apply continuous_pi
    intro i
    exact continuous_subtype_val.comp (labelChart.symm.continuous.comp
      ((continuous_apply i).comp continuous_snd))

def chart (m : ℕ) (hm : m = n-k+n) (x : ↥((F b)ᶜ : Set (M b))) : ↥((F b)ᶜ : Set (M b)) ≃ₜ ULift.{0} (Fin m → ℝ) :=
  let L : (b.Normal × (Fin n → E 1)) ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod]
      change Module.finrank ℝ (b.Free → ℝ) + _ = _
      simp [E, Module.finrank_pi_fintype,b.free_card,hm])
  (localChart b).trans ((Homeomorph.addRight (-(localChart b x))).trans
    (L.toHomeomorph.trans Homeomorph.ulift.symm))

def puncture (x : M b) : Pair.{0} := ⟨TopCat.of (M b),{y | y ≠ x}⟩

def cut (x : ↥((F b)ᶜ : Set (M b))) : P202Specs.Excision.Data.{0} where
  pair := puncture b x.val
  removed := F b
  subset := fun y hy h => x.property (h ▸ hy)
  closure_subset := by
    have ho : IsOpen ({y : M b | y ≠ x.val}) := isOpen_ne_fun continuous_id continuous_const
    have hc : IsClosed (F b) := by
      unfold F
      rw [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun i => isClosed_eq
        ((continuous_apply i).comp continuous_snd) continuous_const
    change closure (F b) ⊆ interior {y : M b | y ≠ x.val}
    rw [ho.interior_eq,hc.closure_eq]
    exact fun y hy h => x.property (h ▸ hy)

def chartPair (m : ℕ) (hm : m = n-k+n) (x : ↥((F b)ᶜ : Set (M b))) :
    (cut b x).excised ≅ P202Specs.ThomClass.modelPair.{0} m := by
  let f := chart b m hm x
  have hx : (f x).down = 0 := by simp [f,chart]; rfl
  have he (y : ↥((F b)ᶜ : Set (M b))) : (f y).down ≠ 0 ↔ y.val ≠ x.val := by
    rw [← hx, ne_eq,ne_eq,ULift.down_inj,f.injective.eq_iff,Subtype.val_inj]
  refine ⟨⟨TopCat.ofHom ⟨f,f.continuous⟩,fun y h => (he y).mpr h⟩,
    ⟨TopCat.ofHom ⟨f.symm,f.symm.continuous⟩,fun y h => (he _).mp ?_⟩,?_,?_⟩
  · change (f (f.symm y)).down ≠ 0
    rw [f.apply_symm_apply]; exact h
  · apply P202Specs.RelativeSingularChains.PairMap.ext
    ext y
    exact f.symm_apply_apply y
  · apply P202Specs.RelativeSingularChains.PairMap.ext
    ext y
    exact f.apply_symm_apply y

/-- Excision removes the closed fat locus away from the chosen point. Each remaining circle has a stereographic coordinate. -/
def localComparison (m : ℕ) (hm : m = n-k+n) (x : ↥((F b)ᶜ : Set (M b))) (i : ℤ) :
    (ordinary ℤ ℤ (puncture b x.val)).homology i ≅ (euclid m).homology i := by
  have := JointTopology.Singular.ordinaryExcision ℤ (cut b x)
  exact (asIso (homologyMap (relativeMap sing (cut b x).inclusion) i)).symm ≪≫
    ((relativeFunctor sing) ⋙ homologyFunctor _ _ i).mapIso (chartPair b m hm x)

section Enlarge
variable {X : Type} [TopologicalSpace X] {A U : Set X} (h : A ⊆ U)
def inc : (⟨TopCat.of X,A⟩ : Pair) ⟶ (⟨TopCat.of X,U⟩ : Pair) := ⟨𝟙 _,h⟩

lemma enlarge (H : C(I × U,U)) (h0 : ∀ x, H (0,x) = x)
    (h1 : ∀ x, (H (1,x)).val ∈ A)
    (hf : ∀ t x, x.val ∈ A → H (t,x) = x) :
    QuasiIso (relativeMap sing (inc h)) := by
  let r : TopCat.of U ⟶ TopCat.of A :=
    TopCat.ofHom ⟨fun x => ⟨(H (1,x)).val,h1 x⟩,
      (continuous_subtype_val.comp
        (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have a : TopCat.Homotopy ((inc h).restrict ≫ r) (𝟙 _) :=
    { toFun := fun p => p.2
      continuous_toFun := continuous_snd
      map_zero_left := fun x => Subtype.ext (congrArg Subtype.val
        (hf 1 ⟨x.val,h x.property⟩ x.property)).symm
      map_one_left := fun _ => rfl }
  have c : TopCat.Homotopy (𝟙 _) (r ≫ (inc h).restrict) :=
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left := h0
      map_one_left := fun _ => rfl }
  apply HomologySequence.quasiIso_τ₃ (P202Specs.RelativeSingularChains.sequenceMap sing (inc h))
    (shortExact_of_degreewise_shortExact _ (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ _))
    (shortExact_of_degreewise_shortExact _ (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ _))
  · rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (P202.PrismHomotopy.homologyIso ℤ ℤ _ r a c.symm i).1
  · change QuasiIso (sing.map (𝟙 (TopCat.of X)))
    rw [sing.map_id]
    infer_instance
end Enlarge

abbrev Radius := Set.Ico (0:ℝ) (1/2)
/-- Stretch the middle interval [r,1-r] onto the whole unit interval and send the discarded intervals to endpoints. -/
def spread (r : Radius) (x : I) : I :=
  ⟨max 0 (min 1 ((x.val-r.val)/(1-2*r.val))),le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩
lemma denPos (r : Radius) : 0 < 1-2*r.val := by linarith [r.property.2]
lemma spreadCont : Continuous (fun z : Radius × I => spread z.1 z.2) := by
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min
    (Continuous.div (by fun_prop) (by fun_prop) fun z => (denPos z.1).ne'))
lemma spreadStart (r : Radius) (hr : r.val = 0) (x : I) : spread r x = x := by
  apply Subtype.ext
  simp [spread,hr,min_eq_right x.property.2,max_eq_right x.property.1]
lemma spreadEnd (r : Radius) (x : I) (h : distEnd x ≤ r.val) :
    spread r x = 0 ∨ spread r x = 1 := by
  rcases min_le_iff.mp h with h|h
  · exact .inl (Subtype.ext (max_eq_left (le_trans (min_le_right _ _)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (denPos r).le))))
  · have e : 1 ≤ (x.val-r.val)/(1-2*r.val) := (le_div_iff₀ (denPos r)).mpr (by linarith)
    exact .inr (Subtype.ext (by simp [spread,min_eq_left e]))
lemma spreadMid (r : Radius) (x : I) (h : (spread r x).val = 1/2) : x.val = 1/2 := by
  unfold spread at h
  simp only at h
  rw [max_def,min_def] at h
  split_ifs at h <;> first | norm_num at h; done | linarith [(div_eq_iff (denPos r).ne').mp h]

structure Stretch where
  mid : S
  d : C(S,ℝ)
  nn : ∀ x, 0 ≤ d x
  small : ∀ x, d x < 1/2 ↔ x ≠ mid
  base : ∀ x, d x = 0 ↔ x = S.point
  f : C(Radius × S,S)
  start : ∀ r : Radius, r.val = 0 → ∀ x, f (r,x) = x
  finish : ∀ r x, d x ≤ r.val → f (r,x) = S.point
  avoids : ∀ r x, x ≠ mid → f (r,x) ≠ mid

lemma stretchExists : Nonempty Stretch := by
  obtain ⟨q,hq,hb,hf,_⟩ := sphereComparison_conditional.{0} 0
  let e := (Homeomorph.funUnique (Fin 1) I).symm
  let p : I → S := q ∘ e
  have hp : IsQuotientMap p := hq.comp e.isQuotientMap
  have base (x : I) : p x = S.point ↔ x = 0 ∨ x = 1 := by
    rw [show p x = S.point ↔ _ from hb (e x)]
    change (∃ _ : Fin 1, x = 0 ∨ x = 1) ↔ _
    simp
  let m : I := ⟨1/2,by constructor <;> norm_num⟩
  have mid (x : I) : p x = p m ↔ x.val = 1/2 := by
    refine ⟨fun h => ?_,fun h => congrArg p (Subtype.ext h)⟩
    rcases hf (e x) (e m) h with g|g
    · exact congrArg Subtype.val (e.injective g)
    · have hm := (base m).mp (h.symm.trans g)
      rcases hm with hm|hm <;> have hh := congrArg Subtype.val hm <;> norm_num [m] at hh
  let l := Function.surjInv hp.surjective
  have pl (x : S) : p (l x) = x := Function.surjInv_eq _ _
  have zero (x : I) : distEnd x = 0 ↔ p x = S.point := by
    rw [base,distEnd,min_eq_iff]
    have := x.property
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change (_ ∧ _) ∨ (_ ∧ _) ↔ x.val = 0 ∨ x.val = 1
    constructor
    · rintro (⟨a,c⟩|⟨a,c⟩) <;> first | left; linarith | right; linarith
    · rintro (a|a) <;> first | left; constructor <;> linarith | right; constructor <;> linarith
  let d := distEnd ∘ l
  have ends (r : Radius) (x : I) (h : distEnd x ≤ r.val) :
      p (spread r x) = S.point := (base _).mpr (spreadEnd r x h)
  let f := fun z : Radius × S => p (spread z.1 (l z.2))
  have cd : Continuous d := by
    apply hp.continuous_iff.mpr
    have eq : d ∘ p = distEnd := by
      funext x
      rcases hf (e (l (p x))) (e x) (pl _) with g|g
      · exact congrArg distEnd (e.injective g)
      · exact ((zero _).mpr g).trans ((zero _).mpr ((pl _).symm.trans g)).symm
    rw [eq]
    unfold distEnd
    fun_prop
  have cf : Continuous f := by
    have : LocallyCompactSpace Radius := isLocallyClosed_Ico.locallyCompactSpace
    apply hp.continuous_lift_prod_right
    have eq (z : Radius × I) : f (z.1,p z.2) = p (spread z.1 z.2) := by
      rcases hf (e (l (p z.2))) (e z.2) (pl _) with g|g
      · simp [f,e.injective g]
      · exact (ends z.1 _ (((zero _).mpr g).trans_le z.1.property.1)).trans
          (ends z.1 _ (((zero _).mpr ((pl _).symm.trans g)).trans_le z.1.property.1)).symm
    simp_rw [eq]
    exact hp.continuous.comp spreadCont
  refine ⟨⟨p m,⟨d,cd⟩,fun x => le_min (l x).property.1 (sub_nonneg.mpr (l x).property.2),
    ?_,fun x => (zero (l x)).trans (by rw [pl]),⟨f,cf⟩,?_,fun r x => ends r (l x),?_⟩⟩
  · intro x
    change min (l x).val (1-(l x).val) < 1/2 ↔ _
    rw [min_lt_iff,ne_eq,← show p (l x) = p m ↔ x = p m by rw [pl],mid]
    constructor
    · rintro (h|h) <;> linarith
    · exact fun h => (lt_or_gt_of_ne h).imp id (fun g => by linarith)
  · exact fun r hr x => (congrArg p (spreadStart r hr _)).trans (pl _)
  · exact fun r x h g => h ((pl x).symm.trans ((mid _).mpr (spreadMid r _ ((mid _).mp g))))

namespace Stretch
variable (a : Stretch)
def wide : Set (M b) := {v | ∃ i, v.2 i ≠ a.mid}
lemma fatWide : F b ⊆ a.wide b := by
  rintro v ⟨i,h⟩
  exact ⟨i,(a.small _).mp (((a.base _).mpr h).trans_lt (by norm_num))⟩

def center : M b := (0,fun _ => a.mid)
def outside : Set (M b) := {v | v ≠ a.center b}
lemma wideOut : a.wide b ⊆ a.outside b := by
  rintro v ⟨i,h⟩ rfl
  exact h rfl
lemma starOut : star b ⊆ a.outside b := fun _ h e => h (congrArg Prod.fst e)
lemma fatOut : F b ⊆ a.outside b := (a.fatWide b).trans (a.wideOut b)

variable [NeZero n]
def size (v : M b) := Finset.univ.inf' Finset.univ_nonempty fun i => a.d (v.2 i)
lemma size_le (v : M b) (i : Fin n) : a.size b v ≤ a.d (v.2 i) :=
  Finset.inf'_le _ (Finset.mem_univ i)
lemma size_nn (v : M b) : 0 ≤ a.size b v := Finset.le_inf' _ _ fun _ _ => a.nn _
lemma size_cont : Continuous (a.size b) :=
  Continuous.finset_inf'_apply _ fun i _ => a.d.continuous.comp
    ((continuous_apply i).comp continuous_snd)

variable (Z : Set (M b))
abbrev W : Set Z := Subtype.val ⁻¹' a.wide b
def rad (t : I) (x : a.W b Z) : Radius :=
  ⟨t.val * a.size b x.val.val,mul_nonneg t.property.1 (a.size_nn b _),by
    obtain ⟨i,h⟩ := x.property
    exact lt_of_le_of_lt (mul_le_of_le_one_left (a.size_nn b _) t.property.2)
      ((a.size_le b _ i).trans_lt ((a.small _).mpr h))⟩
def move (t : I) (x : a.W b Z) : M b :=
  (x.val.val.1,fun i => a.f (a.rad b Z t x,x.val.val.2 i))
lemma moveWide (t : I) (x : a.W b Z) : a.move b Z t x ∈ a.wide b := by
  obtain ⟨i,h⟩ := x.property
  exact ⟨i,a.avoids _ _ h⟩
lemma moveCont : Continuous (fun z : I × a.W b Z => a.move b Z z.1 z.2) := by
  have c : Continuous fun z : I × a.W b Z => z.2.val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have r : Continuous fun z : I × a.W b Z => a.rad b Z z.1 z.2 :=
    ((continuous_subtype_val.comp continuous_fst).mul ((a.size_cont b).comp c)).subtype_mk _
  exact c.fst.prodMk (continuous_pi fun i =>
    a.f.continuous.comp (r.prodMk ((continuous_apply i).comp c.snd)))

/-- The minimum endpoint distance gives a continuous amount of stretching that fixes fat labels. The hypothesis on Z permits restriction to either open set. -/
lemma wideIso (hz : ∀ (x : Z) (y : M b), y.1 = x.val.1 → y ∈ a.wide b → y ∈ Z) :
    QuasiIso (relativeMap sing (inc (show (Subtype.val ⁻¹' F b : Set Z) ⊆ a.W b Z
      from fun _ h => a.fatWide b h))) := by
  let H : C(I × a.W b Z,a.W b Z) :=
    ⟨fun z => ⟨⟨a.move b Z z.1 z.2,hz z.2.val _ rfl (a.moveWide b Z _ _)⟩,
      a.moveWide b Z _ _⟩, ((a.moveCont b Z).subtype_mk _).subtype_mk _⟩
  have fix (t : I) (x : a.W b Z) (h : (a.rad b Z t x).val = 0) : H (t,x) = x := by
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun i => a.start _ h _)))
  apply enlarge _ H
  · exact fun x => fix 0 x (by simp [rad])
  · intro x
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin n))
      (fun i => a.d (x.val.val.2 i))
    refine ⟨i,a.finish (a.rad b Z 1 x) (x.val.val.2 i) ?_⟩
    simpa [rad,size] using hi.ge
  · rintro t x ⟨i,h⟩
    have e := le_antisymm ((a.size_le b _ i).trans_eq ((a.base _).mpr h))
      (a.size_nn b x.val.val)
    exact fix t x (by simp [rad,e])

def widePair : Pair.{0} := subspacePair (a.wide b) Z
def enlargeMap : subspacePair (F b) Z ⟶ a.widePair b Z :=
  inc (show (Subtype.val ⁻¹' F b : Set Z) ⊆ a.W b Z from fun _ h => a.fatWide b h)

omit [NeZero n] in
lemma zeroWide (v : a.outside b) (hv : v.val.1 = 0) : v.val ∈ a.wide b := by
  by_contra h
  exact v.property (Prod.ext hv (funext fun i => by
    by_contra hi
    exact h ⟨i,hi⟩))

def excise : P202Specs.Excision.Data.{0} where
  pair := a.widePair b (a.outside b)
  removed := {v : a.outside b | v.val.1 = 0}
  subset := a.zeroWide b
  closure_subset := by
    have hc : IsClosed {v : a.outside b | v.val.1 = 0} :=
      isClosed_eq continuous_subtype_val.fst continuous_const
    have ho : IsOpen (a.wide b) := by
      unfold wide
      rw [Set.ofPred_exists]
      exact isOpen_iUnion fun i => isOpen_ne_fun
        ((continuous_apply i).comp continuous_snd) continuous_const
    change closure {v : a.outside b | v.val.1 = 0} ⊆ interior (a.W b (a.outside b))
    rw [hc.closure_eq, (ho.preimage continuous_subtype_val).interior_eq]
    exact a.zeroWide b

def starIso : a.widePair b (star b) ≅ (a.excise b).excised where
  hom := ⟨TopCat.ofHom ⟨fun v => ⟨⟨v.val,a.starOut b v.property⟩,v.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩, fun _ h => h⟩
  inv := ⟨TopCat.ofHom ⟨fun v => ⟨v.val.val,v.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,fun _ h => h⟩
  hom_inv_id := by apply P202Specs.RelativeSingularChains.PairMap.ext; rfl
  inv_hom_id := by apply P202Specs.RelativeSingularChains.PairMap.ext; rfl

def j : modelStarPair b ⟶ subspacePair (F b) (a.outside b) :=
  ⟨TopCat.ofHom ⟨fun v => ⟨v.val,a.starOut b v.property⟩,continuous_subtype_val.subtype_mk _⟩,
    fun _ h => h⟩

/-- After enlarging the fat labels, the comparison is excision of the closed zero-normal locus in the punctured model. -/
lemma jIso : QuasiIso (relativeMap sing (a.j b)) := by
  let R := relativeFunctor sing
  have h₁ : QuasiIso (R.map (a.enlargeMap b (star b))) :=
    a.wideIso b _ (fun x _ e _ => fun h => x.property (e.symm.trans h))
  have h₂ : QuasiIso (R.map (a.enlargeMap b (a.outside b))) :=
    a.wideIso b _ (fun _ _ _ hw => a.wideOut b hw)
  have h₃ : QuasiIso (R.map (a.excise b).inclusion) :=
    JointTopology.Singular.ordinaryExcision ℤ (a.excise b)
  have eq : R.map (a.j b) ≫ R.map (a.enlargeMap b (a.outside b)) =
      R.map (a.enlargeMap b (star b)) ≫ R.map (a.starIso b).hom ≫ R.map (a.excise b).inclusion := by
    rw [← R.map_comp,← R.map_comp,← R.map_comp]
    apply R.congr_map
    exact P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
  apply (quasiIso_iff_comp_right (R.map (a.j b)) (R.map (a.enlargeMap b (a.outside b)))).mp
  rw [eq]
  infer_instance

def comparison (m : ℕ) (hm : m = n-k+n) (i : ℤ) :
    (modelChains b).homology i ≅ (euclid m).homology i :=
  compareTriple b (a.outside b) (a.fatOut b) (a.starOut b) (a.jIso b) i ≪≫
    localComparison b m hm ⟨a.center b,fun h => a.fatOut b h rfl⟩ i
end Stretch

/-- Only the total dimension must be positive. The normal factor can have dimension zero. -/
lemma orientation (hn : 0 < n) : Nonempty (Orientation b) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hk : k ≤ n := by simpa using Fintype.card_le_of_surjective _ b.onto
  obtain ⟨a⟩ := stretchExists
  apply orientationOfComparison b (n-k+n-1) (by unfold modelDegree; omega)
  exact a.comparison b _ (by omega)
end Normal

theorem modelVanish : modelVanishSpec := by
  intro n k hn b G _ i hi
  obtain ⟨e⟩ := Normal.orientation b hn
  exact Normal.vanish G b e i hi

theorem modelGenerator : modelGeneratorSpec := by
  intro n k hn b
  obtain ⟨e⟩ := Normal.orientation b hn
  exact Normal.generator b e

end IndexGeometry.TOP05.JamesBonds.Charts.Relative

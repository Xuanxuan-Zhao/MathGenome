import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_12

noncomputable section
open CategoryTheory P202Specs.CupProduct
namespace JointTopology.Characteristic
open ProjectiveFormula
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false
universe w
variable {K R : Type} [RCLike K] [CommRing R] {d : ℕ}
  (μ : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K)
  {X : Type w} [TopologicalSpace X] (V : VBundle K X)

lemma uniqueCoeff (hf : Formula V R std) :
    IsCoeff μ std V (coeff μ std V) ∧ ∀ a, IsCoeff μ std V a → a = coeff μ std V := by
  obtain ⟨π,hπ,_,v,hv,H⟩ := hf
  obtain ⟨_,a,ha,ua,_⟩ := H μ
  have hc : IsCoeff μ std V (coeff μ std V) :=
    Classical.epsilon_spec (show ∃ b, IsCoeff μ std V b from ⟨a,π,hπ,v,hv,ha⟩)
  have eq (b) (hb : IsCoeff μ std V b) : b = a := by
    obtain ⟨q,hq,z,hz,h⟩ := hb
    have : q = π := TopCat.hom_ext (ContinuousMap.ext fun p => (hq p).trans (hπ p).symm)
    subst q
    rw [euler_unique V hz hv] at h
    exact ua b h
  exact ⟨hc,fun b hb => (eq b hb).trans (eq _ hc).symm⟩

lemma atExponent (j : Fin V.rank) :
    classes μ std V (V.rank-j.val) = coeff μ std V j := by
  unfold classes
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  have aux (k : Fin V.rank) (e : k = j) :
      (show d * (V.rank-k.val) = d * (V.rank-j.val) by rw [e]) ▸
        coeff μ std V k = coeff μ std V j := by subst k; rfl
  exact aux ⟨V.rank-(V.rank-j.val),by omega⟩ (Fin.ext (by dsimp; omega))

lemma atZero :
    letI := (μ.ring (TopCat.of X)).gradedRing
    classes μ std V 0 = (GradedMonoid.GOne.one : H R (TopCat.of X) 0) := by
  unfold classes
  rw [dite_eq_left rfl]

lemma above (i : ℕ) (hi : V.rank < i) : classes μ std V i = 0 := by
  unfold classes
  rw [dite_eq_right (by omega),dite_eq_right (by omega)]

lemma laws (hf : ∀ {Y : Type w} [TopologicalSpace Y] (U : VBundle K Y), Formula U R std) :
    Laws μ std V := by
  obtain ⟨hc,hu⟩ := uniqueCoeff μ std V (hf V)
  refine ⟨hc,hu,atExponent μ std V,atZero μ std V,above μ std V,?_⟩
  intro Y _ g i
  let U := V.pullback g
  by_cases hi : i = 0
  · subst i
    letI := (μ.ring (TopCat.of X)).gradedRing
    letI := (μ.ring (TopCat.of X)).algebra
    letI := (μ.ring (TopCat.of Y)).gradedRing
    letI := (μ.ring (TopCat.of Y)).algebra
    rw [atZero,atZero]
    apply DirectSum.of_injective (β := H R (TopCat.of Y)) 0
    erw [← μ.pullback_homogeneous (TopCat.ofHom g) 0]
    exact (map_one (μ.pullback (TopCat.ofHom g))).symm
  by_cases k : V.rank < i
  · rw [above μ std V i k,above μ std U i k,map_zero]
  obtain ⟨π,hπ,_,v,hv,H⟩ := hf V
  obtain ⟨_,a,ha,_,_,nat⟩ := H μ
  obtain ⟨q,hq,_,z,hz,_⟩ := hf U
  have ea := hu a ⟨π,hπ,v,hv,ha⟩
  have eb := (uniqueCoeff μ std U (hf U)).2 _ ⟨q,hq,z,hz,nat Y g q hq z hz⟩
  let j : Fin V.rank := ⟨V.rank-i,by omega⟩
  have e : i = V.rank-j.val := by dsimp [j]; omega
  rw [e,atExponent μ std V j,← ea]
  exact (atExponent μ std U j).trans (congrFun eb.symm j)

theorem real : Characteristic.realType.{w} := by
  intro μ X _ V
  exact laws μ _ V (fun W => ProjectiveFormula.real _ W)

theorem complex : Characteristic.complexType.{w} := by
  intro μ X _ V
  exact laws μ _ V (fun W => ProjectiveFormula.complex _ W)

section Geometry
open Bundles.Frames Bundle ProjectiveDualExistence
variable {B : Type} [TopologicalSpace B] (W : VBundle K B) (h : W.rank = 1)

abbrev ambient := W.pullback (project W).hom

def whole (p : Projective W) : p.line.val ≃ₗ[K] (ambient W).E p :=
  LinearEquiv.ofInjectiveOfFinrankEq p.line.val.subtype (Submodule.subtype_injective _)
    (p.line.property.trans (h.symm.trans
      (VectorBundle.continuousLinearEquivAt K W.F W.E p.base).toLinearEquiv.finrank_eq.symm))

def identify (p : Projective W) :
    (ambient W).dual.E p ≃ₗ[K] (p.line.val →ₗ[K] K) :=
  (LinearMap.toContinuousLinearMap : ((ambient W).E p →ₗ[K] K) ≃ₗ[K] _).symm.trans
    ((whole W h p).symm.arrowCongr (LinearEquiv.refl K K))

abbrev Pair (U : VBundle K B) :=
  {z : (ambient U).dual.Total × Tautological U // z.1.1 = z.2.base}

def value (z : Pair W) : (ambient W).E z.val.1.1 :=
  z.property.symm ▸ (show (ambient W).E z.val.2.base from z.val.2.vector.val)

lemma evaluation : Continuous (fun z : Pair W =>
    identify W h z.val.2.base (z.property ▸ z.val.1.2) z.val.2.vector) := by
  let U := ambient W
  let b := fun z : Pair W => z.val.1.1
  have hv : Continuous (fun z : Pair W => (⟨b z,value W z⟩ : U.Total)) := by
    apply Bundles.Operations.into W (project W).hom
    · exact (FiberBundle.continuous_proj U.dual.F U.dual.E).comp (continuous_subtype_val.fst)
    apply (underlying_cont.comp (continuous_subtype_val.snd :
      Continuous (fun z : Pair W => z.val.2))).congr
    rintro ⟨⟨⟨p,l⟩,⟨q,v⟩⟩,e⟩
    change p = q at e
    subst p
    rfl
  have hl : Continuous (fun z : Pair W => z.val.1) := continuous_subtype_val.fst
  have he : Continuous (fun z : Pair W =>
      (⟨b z,(show U.E (b z) →L[K] K from z.val.1.2) (value W z)⟩ : (VBundle.scalar K (Projective W)).Total)) :=
    continuous_iff_continuousAt.mpr (fun z => ContinuousAt.clm_bundle_apply
      (𝕜 := K) (F₁ := U.F) (F₂ := K) (E₁ := U.E) (E₂ := Bundle.Trivial (Projective W) K)
      (b := b) (ϕ := fun t => t.val.1.2) (v := value W) hl.continuousAt hv.continuousAt)
  apply ((Bundle.Trivial.homeomorphProd (Projective W) K).continuous.comp he).snd.congr
  rintro ⟨⟨⟨p,l⟩,⟨q,v⟩⟩,e⟩
  change p = q at e
  subst p
  rfl
end Geometry

lemma lineCoeff (hf : Formula V R std) (hr : V.rank = 1)
    (b : H R (TopCat.of X) d)
    (norm : ∀ v : H R (P V) d, Euler V std v → v = -hPullback R (project V) d b) :
    DirectSum.of (H R (TopCat.of X)) (d*1) (classes μ std V 1) =
      DirectSum.of _ d b := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  letI := (μ.ring (TopCat.of X)).algebra
  letI := (μ.ring (P V)).gradedRing
  letI := (μ.ring (P V)).algebra
  have hu := (uniqueCoeff μ std V hf).2
  obtain ⟨π,hπ,_,v,hv,form⟩ := hf
  obtain ⟨basis,a,ha,_⟩ := form μ
  have ea := hu a ⟨π,hπ,v,hv,ha⟩
  have eq : π = project V := TopCat.hom_ext (ContinuousMap.ext hπ)
  subst π
  let j : Fin V.rank := ⟨0,by omega⟩
  have h : liftCoeff V a = fun _ => DirectSum.of _ d b := by
    apply basis.1
    apply add_left_cancel (a := (DirectSum.of (H R (P V)) d v)^V.rank)
    refine ha.trans (Eq.symm ?_)
    unfold expand
    rw [Finset.sum_eq_single j,show j.val = 0 from rfl,pow_zero,mul_one]
    · change _ + μ.pullback (project V) (DirectSum.of _ d b) = 0
      rw [hr,pow_one,μ.pullback_homogeneous,norm v hv,map_neg,neg_add_cancel]
    · intro k _ hk
      exact (hk (Fin.ext (by omega))).elim
    · simp
  have lift (i : ℕ) (e : i = V.rank-j.val) :
      DirectSum.of (H R (TopCat.of X)) (d*i) (classes μ std V i) = liftCoeff V a j := by
    subst i
    rw [atExponent,← ea]
    rfl
  exact (lift 1 (by dsimp [j]; omega)).trans (congrFun h j)

section Bridge
open Bundles.LineEuler EulerSpec ProjectiveDualExistence Bundles.Frames
open P202Specs.CohomologyPairs Bundle
attribute [-instance] AddCommGroup.toIntModule
variable {B : Type} [TopologicalSpace B]

lemma readImage {U : VBundle ℝ B} {h : U.rank = d} {hp : 0 < U.rank}
    {O : BOrientationSpec.Orientation U} {φ : ScalarMap O.system R}
    {b : H R (TopCat.of B) d} (hb : Reads U R d h hp O φ b) :
    IsImage φ (integralEuler U O hp) h b := by
  subst d
  intro a ha
  let z := untwistCycle φ U.rank a
  refine ⟨((CX R B).sc U.rank).moduleCatCyclesIso.inv z,?_,?_⟩
  · exact (classOf_π U.rank z).trans (hb.eq_class a ha).symm
  intro s
  unfold cocycleValue
  have e : (CX R B).iCycles U.rank (((CX R B).sc U.rank).moduleCatCyclesIso.inv z) = z.val :=
    ConcreteCategory.congr_hom ((CX R B).sc U.rank).moduleCatCyclesIso_inv_iCycles z
  rw [e]
  exact untwist_apply φ U.rank a.val s

lemma imageEq (W : VBundle K B) {s : DiskSpec.E d → K}
    (D : DualData W R s) {v b : H R (P W) d} (hv : Euler W s v)
    (hb : Reads D.W R d D.rank D.pos D.O D.φ b) : v = b := by
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (integralEuler D.W D.O D.pos)
  have eq := rep_unique (hv.2 D a ha) (readImage hb a ha)
  have aux {m : ℕ} (e : d = m) (he : (e ▸ v : H R (P W) m) = (e ▸ b : H R (P W) m)) :
      v = b := by cases e; exact he
  exact aux D.rank.symm eq

lemma realDual (W : VBundle ℝ B) (h : W.rank = 1)
    {v : H (ZMod 2) (P W) 1} (hv : Euler W (fun z => z 0) v)
    {k : (ambient W).dual.rank = 1} {b : H (ZMod 2) (P W) 1}
    (hb : RealEuler (ambient W).dual k b) : v = b := by
  let U := (ambient W).dual
  obtain ⟨O⟩ := BundleOrientation.construction.1 U
  obtain ⟨φ,hφ,read⟩ := hb O
  refine imageEq W (s := fun z => z 0)
    ⟨U,k,by change 0 < (ambient W).dual.rank; omega,
      fun p => (identify W h p).toAddEquiv,fun p t x => map_smul (identify W h p) t x,
      evaluation W h,O,φ,?_⟩ hv read
  intro p
  let e := (LinearEquiv.ofFinrankEq ℝ (U.E p) (show Module.finrank ℝ ℝ =
    Module.finrank ℝ (U.E p) from (Module.finrank_self ℝ).trans
      (k.symm.trans (VectorBundle.continuousLinearEquivAt ℝ U.F U.E p).toLinearEquiv.finrank_eq.symm))).toContinuousLinearEquiv
  let f := (reindex k realStd.toContinuousLinearEquiv).trans e
  refine ⟨f,identify W h p (e 1), (identify W h p).map_ne_zero_iff.mpr
    (e.map_ne_zero_iff.mpr one_ne_zero),?_,?_⟩
  · intro z
    change identify W h p (e (reindex k realStd.toContinuousLinearEquiv z)) =
      _ • identify W h p (e 1)
    rw [reindex_apply,← map_smul,← map_smul,smul_eq_mul,mul_one]
    rfl
  · intro g hg
    rw [gen_eq U f g hg]
    exact hφ p _ (((BOrientation.fiber U p).1 f).choose_spec.1.2)

lemma stdFormula {n : ℕ} (h : n = 2) (z : DiskSpec.E n) :
    (∑ i : Fin n, if i.val = 0 then (z i : ℂ) else (z i : ℂ) * Complex.I) =
      complexStd (h ▸ z) := by
  subst n
  rw [Fin.sum_univ_two]
  change (z 0 : ℂ) + z 1 * Complex.I = (z 0 : ℂ) + Complex.I * z 1
  rw [mul_comm]

lemma complexDual (W : VBundle ℂ B) (h : W.rank = 1)
    {v : H ℤ (P W) 2} (hv : Euler W (fun z => (z 0 : ℂ) + Complex.I * z 1) v)
    {k : (ambient W).dual.rank = 1} {b : H ℤ (P W) 2}
    (hb : ComplexEuler (ambient W).dual k b) : v = b := by
  let U := (ambient W).dual
  obtain ⟨O⟩ := BundleOrientation.construction.1 U.underlyingReal
  obtain ⟨m,Hm⟩ := hb
  obtain ⟨φ,hφ,read⟩ := Hm O
  refine imageEq W (s := fun z => (z 0 : ℂ) + Complex.I * z 1)
    ⟨U.underlyingReal,m,by change 0 < (ambient W).dual.underlyingReal.rank; omega,
      fun p => (identify W h p).toAddEquiv,fun p t x => map_smul (identify W h p) (t : ℂ) (show U.E p from x),
      evaluation W h,O,φ,?_⟩ hv read
  intro p
  let f := localC U k p p (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have hf : Positive U p f := localC_pos U k _ _ _
  obtain ⟨x,hx,fx⟩ := hf
  refine ⟨f,identify W h p x,(identify W h p).map_ne_zero_iff.mpr hx,?_,
    hφ p f ⟨x,hx,fx⟩⟩
  intro z
  change identify W h p (f z) = complexStd (m ▸ z) • identify W h p x
  rw [fx,stdFormula m,map_smul]

theorem realLine : realLineType := by
  obtain ⟨E,laws,cw⟩ := Bundles.LineEuler.real
  refine ⟨@E,?_,cw⟩
  intro Y _ W h
  refine ⟨(laws W h).1,?_,(laws W h).2⟩
  intro ν
  apply DirectSum.of_injective (β := H (ZMod 2) (TopCat.of Y)) 1
  refine lineCoeff ν (d := 1) (fun z => z 0) W (ProjectiveFormula.real _ W) h (E W h) ?_
  intro v hv
  let U := ambient W
  obtain ⟨k,eq⟩ := (laws U h).2.1
  refine (realDual W h hv (laws U.dual k).1).trans (eq.trans ?_)
  obtain ⟨α,hα,hb⟩ := (laws U h).1 (BundleOrientation.construction.1 U).some
  obtain ⟨β,hβ,hd⟩ := (laws W h).1 (BundleOrientation.construction.1 W).some
  exact (real_compare EulerLaws.natural BundleOrientation.construction.2.2 hα hβ hb hd
    (project W).hom (fun p => ContinuousLinearEquiv.refl ℝ (W.E p.base))
    (Pullback.continuous_lift W.F W.E (project W).hom)).trans (negModTwo _).symm

theorem complexLine : complexLineType := by
  obtain ⟨E,laws,cw⟩ := Bundles.LineEuler.complex
  refine ⟨@E,?_,cw⟩
  intro Y _ W h
  refine ⟨(laws W h).1,?_,(laws W h).2⟩
  intro ν
  apply DirectSum.of_injective (β := H ℤ (TopCat.of Y)) 2
  refine lineCoeff ν (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) W
    (ProjectiveFormula.complex _ W) h (E W h) ?_
  intro v hv
  let U := ambient W
  obtain ⟨k,eq⟩ := (laws U h).2.1
  refine (complexDual W h hv (laws U.dual k).1).trans (eq.trans (congrArg Neg.neg ?_))
  obtain ⟨α,hα,hb⟩ := (laws U h).1.choose_spec
    (BundleOrientation.construction.1 U.underlyingReal).some
  obtain ⟨β,hβ,hd⟩ := (laws W h).1.choose_spec
    (BundleOrientation.construction.1 W.underlyingReal).some
  exact complex_compare EulerLaws.natural BundleOrientation.construction.2.2
    (V := U) (W := W) (r := false) h hα hβ hb hd (project W).hom
    (fun p => ContinuousLinearEquiv.refl ℝ (W.underlyingReal.E p.base))
    (fun _ _ _ => rfl) (Pullback.continuous_lift W.F W.E (project W).hom)

end Bridge
end JointTopology.Characteristic

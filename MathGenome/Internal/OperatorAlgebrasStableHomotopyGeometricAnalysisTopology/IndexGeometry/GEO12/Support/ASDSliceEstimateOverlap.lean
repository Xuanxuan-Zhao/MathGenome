import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSliceEstimateOverlap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev Filter Set
open scoped NNReal ENNReal ContDiff Matrix Topology Manifold
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas GaugeSpaces.Change
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open private Jet Jet.mk Jet.add Jet.unique Jet.congr smoothJet pd pdSmooth decomposeIndex
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

namespace Transfer
variable {U S : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "vol(" A ")" => volume.restrict (A : Set X)

private theorem weakJet (w : W U p 1) (j : I) :
    Jet U j (sobolevUnderlying w) (firstWeakDerivative w j) := by
  obtain ⟨f,hf,hl⟩ := (acl_characterization 4 (by decide) ℂ U j (sobolevUnderlying w)
    (firstWeakDerivative w j) (domainLp_locallyIntegrable U p _)
    (domainLp_locallyIntegrable U p _)).mp (sobolev_derivative_distribution U 1 p w (firstIndex j))
  refine Jet.mk (Lp.memLp _).aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable ?_
  filter_upwards [hl,ACL.ae_on_fibers j hf] with z hz he
  refine ⟨_,hz.1.continuousOn (ACL.fiber_isOpen U j z),?_⟩
  filter_upwards [hz.2,he] with t ht et
  exact ⟨et.symm,ht⟩

private theorem prodJet {a b f g : X → ℂ} {j : I} (ha : Jet U j a b) (hf : Jet U j f g) :
    Jet U j (fun x => a x * f x) (fun x => b x * f x + a x * g x) := by
  obtain ⟨av,ad,al⟩ := ha
  obtain ⟨fv,fd,fl⟩ := hf
  refine Jet.mk (av.mul fv) ((ad.mul fv).add (av.mul fd)) ?_
  filter_upwards [al,fl] with z hz gz
  obtain ⟨c,hc,hd⟩ := hz
  obtain ⟨d,kc,kd⟩ := gz
  refine ⟨c*d,hc.mul kc,?_⟩
  filter_upwards [hd,kd] with t ht kt
  have H := ht.2.mul kt.2
  rw [ht.1,kt.1] at H
  exact ⟨congrArg₂ (· * ·) ht.1 kt.1,H⟩

variable {Z : Type} {R : Z → ℝ} {f g : Z → X → ℂ}
private def Bound (U : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (R : Z → ℝ)
    (f : Z → X → ℂ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ∃ v : DomainLp ℂ U p, v =ᵐ[vol(U)] f z ∧ ‖v‖ ≤ C * R z

private theorem Bound.add (hf : Bound U p R f) (hg : Bound U p R g) :
    Bound U p R (fun z x => f z x + g z x) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,fun z => ?_⟩
  obtain ⟨v,hv,bv⟩ := ha z
  obtain ⟨w,hw,bw⟩ := hb z
  refine ⟨v+w,?_,(norm_add_le _ _).trans ((add_le_add bv bw).trans_eq (add_mul _ _ _).symm)⟩
  filter_upwards [Lp.coeFn_add v w,hv,hw] with x he h k
  exact he.trans (congrArg₂ (· + ·) h k)

private def Smooth (U : Opens X) (a : X → ℂ) :=
  ∃ S : Opens X, IsCompact (closure (U : Set X)) ∧ closure (U : Set X) ⊆ S ∧
    ContDiffOn ℝ ∞ a (S : Set X)
variable {a : X → ℂ}

private theorem Smooth.partial (h : Smooth U a) (j : I) : Smooth U (pd j a) := by
  obtain ⟨S,hk,hs,ha⟩ := h
  exact ⟨S,hk,hs,pdSmooth ha j⟩

private theorem Bound.mul (ha : Smooth U a) (hf : Bound U p R f) :
    Bound U p R (fun z x => a x * f z x) := by
  obtain ⟨S,hk,hs,ha⟩ := ha
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (ha.continuousOn.mono hs)
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨|B| * C,mul_nonneg (abs_nonneg _) hC,fun z => ?_⟩
  obtain ⟨v,hv,bv⟩ := hf z
  have he : ∀ᵐ x ∂vol(U), ‖a x * v x‖ ≤ |B| * ‖v x‖ := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hB x (subset_closure hx)).trans (le_abs_self _)) (norm_nonneg _)
  have hm := (Lp.memLp v).of_le_mul (f := fun x => a x * v x) (c := |B|)
    (((ha.continuousOn.mono (subset_closure.trans hs)).aestronglyMeasurable
      U.isOpen.measurableSet).mul (Lp.memLp v).aestronglyMeasurable) he
  refine ⟨hm.toLp _,hm.coeFn_toLp.trans (hv.mono fun x h => congrArg (a x * ·) h),?_⟩
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left bv (abs_nonneg _))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hm.coeFn_toLp,he] with x hx e
  rw [hx]
  exact e

/-- Uniform control through order n. Each derivative has its own constant independent
of z. Linewise derivative uniqueness suffices for comparison with Sobolev sections. -/
private def Good (U : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (R : Z → ℝ)
    (f : Z → X → ℂ) : ℕ → Prop
  | 0 => Bound U p R f
  | n+1 => Good U p R f n ∧ ∀ j : I, ∃ g : Z → X → ℂ,
      (∀ z, Jet U j (f z) (g z)) ∧ Good U p R g n

variable {n : ℕ}
private theorem Good.add (hf : Good U p R f n) (hg : Good U p R g n) :
    Good U p R (fun z x => f z x + g z x) n := by
  induction n generalizing f g with
  | zero => exact Bound.add hf hg
  | succ n ih =>
    rw [Good] at hf hg ⊢
    refine ⟨ih hf.1 hg.1,fun j => ?_⟩
    obtain ⟨b,hb,eb⟩ := hf.2 j
    obtain ⟨c,hc,ec⟩ := hg.2 j
    exact ⟨_,fun z => Jet.add (hb z) (hc z),ih eb ec⟩

private theorem Good.mul (ha : Smooth U a) (hf : Good U p R f n) :
    Good U p R (fun z x => a x * f z x) n := by
  induction n generalizing f a with
  | zero => exact Bound.mul ha hf
  | succ n ih =>
    rw [Good] at hf ⊢
    refine ⟨ih ha hf.1,fun j => ?_⟩
    obtain ⟨b,hb,eb⟩ := hf.2 j
    have h := (ih (ha.partial j) hf.1).add (ih ha eb)
    obtain ⟨S,_,hs,ha⟩ := ha
    exact ⟨_,fun z => prodJet (smoothJet (Ω := U) (ha.mono (subset_closure.trans hs)) j)
      (hb z),h⟩

private theorem Good.zero (U : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (R : Z → ℝ) (n : ℕ) :
    Good U p R (fun _ _ => 0) n := by
  induction n with
  | zero =>
    exact ⟨0,le_rfl,fun _ => ⟨0,Lp.coeFn_zero ..,by simp⟩⟩
  | succ n ih =>
    rw [Good]
    refine ⟨ih,fun j => ⟨_,fun _ => ?_,ih⟩⟩
    refine Jet.mk aestronglyMeasurable_const aestronglyMeasurable_const ?_
    exact
      .of_forall fun _ => ⟨fun _ => 0,continuousOn_const,
        .of_forall fun t => ⟨rfl,hasDerivAt_const t (0 : ℂ)⟩⟩

private theorem Good.sum {ι : Type} [Fintype ι] (b : ι → Z → X → ℂ)
    (hb : ∀ i, Good U p R (b i) n) :
    Good U p R (fun z x => ∑ i, b i z x) n := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using Good.zero U p R n
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hb i).add ih

variable {L K : ℝ≥0} (c : BiLipschitzChart S U L K)
private def jac (j k : I) (x : X) : ℂ := chartDerivative c x (coordinateVector 4 j) k

private theorem chain (s : S ≤ Ω) (w : W Ω p 1) (j : I) :
    Jet U j (fun x => sobolevUnderlying w (c.toFun x))
      (fun x => ∑ k, jac c j k x * firstWeakDerivative w k (c.toFun x)) := by
  obtain ⟨T,hT,hD,_⟩ := bilipschitz_sobolevPullback 4 (by decide) ℂ S U L K c p
  let b := Extension.sobolevRestrict s 1 p w
  have e (α : SobolevIndex 4 1) := c.ae_comp
    (Extension.sobolevRestrict_derivative_ae s 1 p w α)
  apply Jet.congr (weakJet (T b) j) ((hT b).trans (e (zeroSobolevIndex 4 1)))
  apply (hD b j).trans
  filter_upwards [ae_all_iff.mpr fun k => e (firstIndex k)] with x hx
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.real_smul]
  exact congrArg (jac c j k x * ·) (hx k)

/-- Pull back the section and its first derivatives separately. The second
application of the product rule differentiates the Jacobian coefficients. -/
private theorem pullGood (s : S ≤ Ω) (hJ : ∀ j k, Smooth U (jac c j k))
    (w : Z → W Ω p 2)
    (h : ∀ z α, (eLpNorm (sobolevDerivative (w z) α) p vol(S)).toReal ≤ R z) :
    Good U p R (fun z x => sobolevUnderlying (w z) (c.toFun x)) 2 := by
  have base (α : SobolevIndex 4 2) :
      Good U p R (fun z x => sobolevDerivative (w z) α (c.toFun x)) 0 := by
    let T := c.lpPullback ℂ p
    refine ⟨‖T‖,norm_nonneg _,fun z => ?_⟩
    have hm := (Lp.memLp (sobolevDerivative (w z) α)).mono_measure
      (Measure.restrict_mono (show (S : Set X) ⊆ Ω from s) le_rfl)
    let b := hm.toLp _
    refine ⟨T b,(c.lpPullback_ae ℂ p b).trans (c.ae_comp hm.coeFn_toLp),
      (T.le_opNorm b).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩
    rw [show b = hm.toLp _ from rfl,Lp.norm_toLp]
    exact h z α
  have first (β : SobolevIndex 4 1) :
      Good U p R (fun z x => sobolevUnderlying (jetPart Ω p β (w z)) (c.toFun x)) 1 := by
    rw [Good]
    refine ⟨base (jetSum (zeroSobolevIndex 4 1) β),fun j =>
      ⟨_,fun z => chain c s (jetPart Ω p β (w z)) j,?_⟩⟩
    apply Good.sum
    intro k
    exact Good.mul (hJ j k) (base (jetSum (firstIndex k) β))
  have e (z : Z) : sobolevUnderlying (jetPart Ω p (zeroSobolevIndex 4 1) (w z)) =
      sobolevUnderlying (w z) := jetPart_value _ _
  have step := first (zeroSobolevIndex 4 1)
  simp only [e] at step
  rw [Good]
  refine ⟨step,fun j => ?_⟩
  have hj (z : Z) := chain c s (jetPart Ω p (zeroSobolevIndex 4 1) (w z)) j
  have eq (z : Z) (k : I) : firstWeakDerivative (jetPart Ω p (zeroSobolevIndex 4 1) (w z)) k =
      sobolevUnderlying (jetPart Ω p (firstIndex k) (w z)) := by
    rw [jetPart_value]
    change sobolevDerivative _ (jetSum _ _) = _
    congr 1
  simp only [e,eq] at hj
  refine ⟨_,hj,?_⟩
  apply Good.sum
  intro k
  exact Good.mul (hJ j k) (first (firstIndex k))

private theorem restricted (s : U ≤ Ω) (w : W Ω p 1) (j : I) :
    Jet U j (sobolevUnderlying w) (firstWeakDerivative w j) :=
  Jet.congr (weakJet (Extension.sobolevRestrict s 1 p w) j)
    (Extension.sobolevRestrict_derivative_ae s 1 p w (zeroSobolevIndex 4 1))
    (Extension.sobolevRestrict_derivative_ae s 1 p w (firstIndex j))

private theorem Bound.congr (hf : Bound U p R f) (e : ∀ z, f z =ᵐ[vol(U)] g z) :
    Bound U p R g := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,fun z => ?_⟩
  obtain ⟨v,hv,b⟩ := h z
  exact ⟨v,hv.trans (e z),b⟩

private theorem readFirst (s : U ≤ Ω) (hf : Good U p R f 1)
    (w : Z → W Ω p 1) (e : ∀ z, f z =ᵐ[vol(U)] sobolevUnderlying (w z))
    (β : SobolevIndex 4 1) :
    Bound U p R (fun z => sobolevDerivative (w z) β) := by
  rw [Good] at hf
  by_cases h : β.val = 0
  · rw [show β = zeroSobolevIndex 4 1 from Subtype.ext h]
    exact Bound.congr hf.1 e
  have h1 : β.val.card = 1 := by
    have := β.property
    have := Multiset.card_eq_zero.not.mpr h
    omega
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp h1
  rw [show β = firstIndex j from Subtype.ext hj]
  obtain ⟨b,hb,eb⟩ := hf.2 j
  exact Bound.congr eb fun z => Jet.unique (hb z) (restricted s (w z) j) (e z)

private theorem readSecond (s : U ≤ Ω) (hf : Good U p R f 2)
    (w : Z → W Ω p 2) (e : ∀ z, f z =ᵐ[vol(U)] sobolevUnderlying (w z))
    (α : SobolevIndex 4 2) :
    Bound U p R (fun z => sobolevDerivative (w z) α) := by
  rw [Good] at hf
  rcases decomposeIndex α with rfl | ⟨j,β,hβ⟩
  · rw [Good] at hf
    exact Bound.congr hf.1.1 e
  obtain ⟨b,hb,eb⟩ := hf.2 j
  rw [show α = jetSum β (firstIndex j) from Subtype.ext hβ]
  apply readFirst s eb (fun z => jetPart Ω p (firstIndex j) (w z)) _ β
  intro z
  have hj := restricted s (jetPart Ω p (zeroSobolevIndex 4 1) (w z)) j
  rw [jetPart_value] at hj ⊢
  apply Jet.unique (hb z) _ (e z)
  change Jet U j _ (sobolevDerivative (w z) (jetSum (firstIndex j) (zeroSobolevIndex 4 1))) at hj
  simpa only [jetSum,zeroSobolevIndex,add_zero] using! hj

variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
private def extDom (a b : Patch B) : Opens X :=
  ⟨b.D ∩ b.param ⁻¹' a.W,b.smooth.continuousOn.isOpen_inter_preimage b.openD a.openW⟩
private def coord (a b : Patch B) := a.coord ∘ b.param

private theorem coordSmooth (a b : Patch B) :
    ContDiffOn ℝ ∞ (coord a b) (extDom a b : Set X) :=
  (a.inverse.comp (b.smooth.mono (show (extDom a b : Set X) ⊆ b.D from
    fun _ h => h.1)) (fun _ h => h.2)).contDiffOn

private theorem coordInv (a b : Patch B) {x : X} (h : x ∈ extDom a b) :
    coord b a (coord a b x) = x := by
  simp only [coord,Function.comp_apply,a.right h.2,b.left h.1]

private theorem coordMem (a b : Patch B) {x : X} (h : x ∈ extDom a b) :
    coord a b x ∈ extDom b a := by
  refine ⟨a.backward h.2,?_⟩
  change a.param (a.coord (b.param x)) ∈ b.W
  rw [a.right h.2]
  exact b.forward h.1

/-- Choose A in the extended charts before intersecting with the unit ball. -/
private theorem localChart (a b : Patch B) {x y : X} (hx : x ∈ Metric.closedBall 0 1)
    (hy : y ∈ Ω) (e : a.param y = b.param x) {V : Set X} (ho : IsOpen V) (hv : y ∈ V) :
    ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ ∃ U S : Opens X,
      (U : Set X) = A ∩ (Ω : Set X) ∧ (S : Set X) ⊆ V ∧
      IsCompact (closure (U : Set X)) ∧ closure (U : Set X) ⊆ extDom a b ∧
      ∃ L K : ℝ≥0, ∃ c : BiLipschitzChart S U L K, c.toFun = coord a b := by
  have hy' := a.large (Metric.ball_subset_closedBall hy)
  have hx' : x ∈ extDom a b := ⟨b.large hx, show b.param x ∈ a.W from e ▸ a.forward hy'⟩
  have ey : coord a b x = y := by rw [coord,Function.comp_apply,← e,a.left hy']
  have loc {a b : Patch B} {z : X} (h : z ∈ extDom a b) :=
    (((coordSmooth a b).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
      ((extDom a b).isOpen.mem_nhds h)).exists_lipschitzOnWith
  obtain ⟨L,F,hF,l⟩ := loc hx'
  obtain ⟨K,T,hT,k⟩ := loc (coordMem a b hx')
  have hn := (extDom a b).isOpen.mem_nhds hx'
  have hp := ((coordSmooth a b).continuousOn.continuousAt hn).preimage_mem_nhds
    (inter_mem hT (ho.mem_nhds (ey.symm ▸ hv)))
  obtain ⟨s,hs,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hn (inter_mem hF hp))
  let U : Opens X := ⟨Metric.ball x s ∩ (Ω : Set X),Metric.isOpen_ball.inter Ω.isOpen⟩
  have sub : (U : Set X) ⊆ Metric.closedBall x s := fun _ h => Metric.ball_subset_closedBall h.1
  have cl := closure_minimal sub Metric.isClosed_closedBall
  have subD : (U : Set X) ⊆ extDom a b := fun _ h => (hs' (sub h)).1
  let S : Opens X := ⟨(extDom b a : Set X) ∩ coord b a ⁻¹' (U : Set X),
    (coordSmooth b a).continuousOn.isOpen_inter_preimage (extDom b a).isOpen U.isOpen⟩
  have subT : (S : Set X) ⊆ T ∩ V := by
    intro z h
    have m : coord a b (coord b a z) ∈ T ∩ V := (hs' (sub h.2)).2.2
    rwa [coordInv b a h.1] at m
  refine ⟨_,Metric.isOpen_ball,Metric.mem_ball_self hs,U,S,rfl,
    fun _ h => (subT h).2,(isCompact_closedBall x s).of_isClosed_subset isClosed_closure cl,
    fun _ h => (hs' (cl h)).1,L,K,?_⟩
  exact ⟨{
    toFun := coord a b
    invFun := coord b a
    mapsTo := fun z h => ⟨coordMem a b (subD h),
      show coord b a (coord a b z) ∈ U by rwa [coordInv a b (subD h)]⟩
    inv_mapsTo := fun _ h => h.2
    left_inv := fun _ h => coordInv a b (subD h)
    right_inv := fun _ h => coordInv b a h.1
    lipschitz := l.mono fun _ h => (hs' (sub h)).2.1
    inv_lipschitz := k.mono fun _ h => (subT h).1 },rfl⟩

/-- Discard the exceptional sets of all pieces at once by countability. -/
private theorem frameEq (P : Presentation B p) (i l : Fin P.n) (u : Maps P)
    (hu : LogSection P u) (s : (U : Set X) ⊆ domain (P.patch i) (P.patch l)) :
    ∀ᵐ x ∂vol(U), value (u l) x =
      (transition (P.patch i) (P.patch l) x)ᴴ *
        (value (u i) (coord (P.patch i) (P.patch l) x) *
          transition (P.patch i) (P.patch l) x) := by
  let t := transition (P.patch i) (P.patch l)
  let F := coord (P.patch i) (P.patch l)
  have each (d : Overlap Ω p G) (hd : d ∈ P.pieces i l) :
      ∀ᵐ x ∂volume, x ∈ d.V → value (u l) x = (t x)ᴴ * (value (u i) (F x) * t x) := by
    apply (ae_restrict_iff' d.V.isOpen.measurableSet).mp
    have h := P.valid i l d hd
    filter_upwards [hu.2 i l d hd,h.2.2,d.group,ae_restrict_mem d.V.isOpen.measurableSet]
      with x he ht hg hx
    change value d.t x = t x ∧ _ at ht
    rw [ht.1] at hg he
    rw [show d.c.toFun x = F x from h.2.1 hx] at he
    rw [he,← Matrix.mul_assoc,(G.unitary _ hg).1,Matrix.one_mul]
  apply (ae_restrict_iff' U.isOpen.measurableSet).mpr
  filter_upwards [(ae_ball_iff (P.countable i l)).mpr each] with x hx
  intro h
  obtain ⟨d,hd,hm⟩ := P.covers i l x (s h)
  exact hx d hd hm

private theorem matrixGood (t : X → Mat r) (ht : ∀ j k, Smooth U (fun x => t x j k))
    (v : Z → X → Mat r) (hv : ∀ j k, Good U p R (fun z x => v z x j k) 2)
    (j k : Fin r) :
    Good U p R (fun z x => ((t x)ᴴ * (v z x * t x)) j k) 2 := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  apply Good.sum
  intro m
  have hc : Smooth U (fun x => star (t x m j)) := by
    obtain ⟨D,hk,hs,h⟩ := ht m j
    exact ⟨D,hk,hs,Complex.conjCLE.contDiff.comp_contDiffOn h⟩
  apply Good.mul hc
  apply Good.sum
  intro n
  simp_rw [mul_comm (v _ _ m n)]
  exact Good.mul (ht n k) (hv m n)

private theorem collect {ι : Type} [Fintype ι] (hR : ∀ z, 0 ≤ R z)
    (b : ι → Z → X → ℂ) (hb : ∀ i, Bound U p R (b i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z i, (eLpNorm (b i z) p vol(U)).toReal ≤ C * R z := by
  classical
  unfold Bound at hb
  choose C hC hw using hb
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,fun z i => ?_⟩
  obtain ⟨v,hv,bv⟩ := hw i z
  rw [← eLpNorm_congr_ae hv,← Lp.norm_def]
  exact bv.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i)) (hR z))

private theorem transfer (P : Presentation B p) (i l : Fin P.n)
    (s : S ≤ Ω) (t : U ≤ Ω) (hk : IsCompact (closure (U : Set X)))
    (hs : closure (U : Set X) ⊆ extDom (P.patch i) (P.patch l))
    (hc : c.toFun = coord (P.patch i) (P.patch l))
    (u : Z → Maps P) (hu : ∀ z, LogSection P (u z))
    (h : ∀ z j k α, (eLpNorm (sobolevDerivative (u z i j k) α) p vol(S)).toReal ≤ R z)
    (j k : Fin r) (α : SobolevIndex 4 2) :
    Bound U p R (fun z => sobolevDerivative (u z l j k) α) := by
  let a := P.patch i
  let b := P.patch l
  let D := extDom a b
  have smooth : ContDiffOn ℝ ∞ c.toFun (D : Set X) := hc.symm ▸ coordSmooth a b
  have hJ (m n : I) : Smooth U (jac c m n) := by
    let A : X →L[ℝ] ℝ := PiLp.proj 2 _ n
    exact ⟨D,hk,hs,Complex.ofRealCLM.contDiff.comp_contDiffOn
      (A.contDiff.comp_contDiffOn (pdSmooth (Ω := D) smooth m))⟩
  have ht (m n : Fin r) : Smooth U (fun x => transition a b x m n) := by
    have map : MapsTo b.param (D : Set X) (B.patch a.frame ∩ B.patch b.frame) :=
      fun _ h => ⟨a.sub h.2,b.sub (b.forward h.1)⟩
    exact ⟨D,hk,hs,((B.smooth a.frame b.frame m n).comp
      (b.smooth.mono (show (D : Set X) ⊆ b.D from fun _ h => h.1)) map).contDiffOn⟩
  have good := matrixGood (transition a b) ht (fun z x => value (u z i) (c.toFun x))
    (p := p) (R := R) (fun m n =>
      pullGood c s hJ (fun z => u z i m n) (fun z => h z m n)) j k
  have dom : (U : Set X) ⊆ domain a b := by
    intro x hx
    refine ⟨t hx,c.toFun x,s (c.mapsTo hx),?_⟩
    rw [hc]
    exact a.right (hs (subset_closure hx)).2
  apply readSecond t good (fun z => u z l j k) _ α
  intro z
  rw [hc]
  filter_upwards [frameEq P i l (u z) (hu z) dom] with x hx
  exact congrArg (fun m : Mat r => m j k) hx.symm

end Transfer
open Transfer
/-- Transfer local derivative bounds even at a boundary point of the receiving chart. -/
theorem overlap_estimate :
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
    ∀ (P : Presentation B q),
    ∀ i l : Fin P.n, ∀ x ∈ Metric.closedBall (0 : X) 1,
      ∀ y ∈ (Ω : Set X), (P.patch i).param y = (P.patch l).param x →
      ∀ V : Set X, IsOpen V → y ∈ V → V ⊆ (Ω : Set X) →
      ∃ U : Set X, ∃ D : ℝ, IsOpen U ∧ x ∈ U ∧ 0 ≤ D ∧
      ∀ u : Maps P, LogSection P u → ∀ N : ℝ, 0 ≤ N →
      (∀ j k α, (eLpNorm (sobolevDerivative (u i j k) α) (q : ℝ≥0∞) (μ.restrict V)).toReal ≤ N) →
      ∀ j k α, (eLpNorm (sobolevDerivative (u l j k) α) (q : ℝ≥0∞) (μ.restrict U)).toReal ≤ D * N := by

  intro M _ r G B q inst _ _ P i l x hx y hy e V ho hv hV
  obtain ⟨A,hA,ha,U,S,hU,hS,hk,hs,L,K,c,hc⟩ :=
    localChart (P.patch i) (P.patch l) hx hy e ho hv
  have s : S ≤ Ω := hS.trans hV
  have t : U ≤ Ω := fun _ h => ((show (U : Set X) ⊆ A ∩ (Ω : Set X) from hU.le) h).2
  let Z := {z : Maps P × ℝ // LogSection P z.1 ∧ 0 ≤ z.2 ∧
    ∀ j k α, (eLpNorm (sobolevDerivative (z.1 i j k) α) (q : ℝ≥0∞) (μ.restrict V)).toReal ≤ z.2}
  let u (z : Z) := z.val.1
  let R (z : Z) := z.val.2
  have small (z : Z) (j k : Fin r) (α : SobolevIndex 4 2) :
      (eLpNorm (sobolevDerivative (u z i j k) α) (q : ℝ≥0∞)
        (volume.restrict (S : Set X))).toReal ≤ R z := by
    have hm : volume.restrict (S : Set X) ≤ μ.restrict V := by
      unfold μ
      rw [Measure.restrict_restrict ho.measurableSet,inter_eq_left.mpr hV]
      exact Measure.restrict_mono hS le_rfl
    exact (ENNReal.toReal_mono ((Lp.memLp (sobolevDerivative (u z i j k) α)).restrict V).eLpNorm_ne_top
      (eLpNorm_mono_measure _ hm)).trans (z.property.2.2 j k α)
  obtain ⟨C,hC,hb⟩ := collect (U := U) (p := (q : ℝ≥0∞)) (R := R) (fun z => z.property.2.1)
    (fun d : Fin r × Fin r × SobolevIndex 4 2 => fun z =>
      ⇑(sobolevDerivative (u z l d.1 d.2.1) d.2.2))
    (fun d => transfer c P i l s t hk hs hc u (fun z => z.property.1) small d.1 d.2.1 d.2.2)
  refine ⟨A,C,hA,ha,hC,?_⟩
  intro v hlog N hN bound j k α
  unfold μ
  rw [Measure.restrict_restrict hA.measurableSet,← hU]
  exact hb ⟨(v,N),hlog,hN,bound⟩ (j,k,α)

end IndexGeometry.GEO12.ASDSlice

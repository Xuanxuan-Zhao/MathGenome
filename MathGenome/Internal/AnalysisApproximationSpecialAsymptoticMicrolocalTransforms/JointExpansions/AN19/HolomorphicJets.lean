import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HolomorphicJets
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GermBridge
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.OperatorSheaf

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filter Topology
open FourVolumes.AN05.GermSeries TopCat.Presheaf
universe u
namespace JointExpansions.AN19.Jets
open JetSpec AnalyticSpec OperatorSpec
set_option maxHeartbeats 800000
variable {n m p : ℕ}

def K (n : ℕ) (c : ℂ) : Rn n :=
  ⟨(fun _ : Cn n => c : Filter.Germ (𝓝 (0 : Cn n)) ℂ), (fun _ : Cn n => c), ⟨Set.univ,isOpen_univ,trivial,
    (holomorphicIff isOpen_univ).2 (by fun_prop)⟩,rfl⟩

lemma scale (u : Rn n) (c : ℂ) (α : MultiIndex n) :
    coeff n (K n c * u) α = c * coeff n u α := by
  suffices h : Represents (K n c * u) (fun β => c * coeff n u β) from
    congrFun ((rep _).unique h) α
  obtain ⟨f,e,F⟩ := rep u
  refine ⟨fun z => c * f z,?_,F.mono fun z hz => by simpa [mul_assoc] using hz.mul_left c⟩
  change _ = (K n c).val * u.val
  rw [← e]
  rfl

def monoG (α : MultiIndex n) : Rn n := ∏ j, coordinateGerm j ^ α j

lemma monoVal (α : MultiIndex n) :
    (monoG α).val = (fun z => multiPow z α : Filter.Germ (𝓝 (0 : Cn n)) ℂ) := by
  let R := Filter.Germ.coeRingHom (R := ℂ) (𝓝 (0 : Cn n))
  have e : (fun z => multiPow z α) = ∏ j, (fun z : Cn n => z j) ^ α j := by
    funext z
    simp [Finset.prod_apply,multiPow]
  rw [e]
  change (germRing _).subtype (∏ j, coordinateGerm j ^ α j) = R _
  simp only [map_prod,map_pow]
  rfl

lemma monoCoeff (α β : MultiIndex n) :
    coeff n (monoG α) β = if β = α then 1 else 0 := by
  suffices h : Represents (monoG α) (fun γ => if γ = α then 1 else 0) from
    congrFun ((rep _).unique h) β
  refine ⟨_,(monoVal α).symm,Eventually.of_forall fun z => ?_⟩
  simpa using hasSum_single (f := fun γ => (if γ = α then (1 : ℂ) else 0) * multiPow z γ)
    α (by intro γ h; simp [h])

lemma taylor (k : ℕ) (u : Rn n) :
    u - ∑ α : Indices n k, K n (coeff n u α.val) * monoG α.val ∈ coordIdeal n ^ (k+1) := by
  apply mem_pow
  intro β h
  let b : Indices n k := ⟨β,FiberSeries.below_mem h⟩
  simp only [map_sub,map_sum,Pi.sub_apply,Finset.sum_apply,scale,monoCoeff]
  rw [Finset.sum_eq_single b]
  · simp [b]
  · intro a _ ha
    simp [show β ≠ a.val from fun e => ha (Subtype.ext e.symm)]
  · simp

lemma factorialNe (α : MultiIndex n) : (multiFactorial α : ℂ) ≠ 0 := by
  have h : multiFactorial α ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
  exact_mod_cast h

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  (e : coordinateChart A n) {U V : Opens X}
abbrev St (x : X) := OperatorSpec.Germ O x
def E (x : X) (h : x ∈ e.val.source) : St O x ≃+* Rn n :=
  (chartGerms O e x h).2.2.choose
def ev (x : X) (h : x ∈ e.val.source) : St O x →+* ℂ :=
  (germValue 0).comp (E O e x h).toRingHom

lemma localRep (s : Scalars O.ring V) (x : X) (hx : x ∈ V) (he : x ∈ e.val.source) :
    ∃ g : Cn n → ℂ, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ V, O.eval V s ⟨y,hy⟩ = g (e.val y) := by
  obtain ⟨g,_,W,hw,hg⟩ := (O.image V _).mp ⟨s,rfl⟩ ⟨x,hx⟩ n e.val e.property he
  exact ⟨g,(W.isOpen.eventually_mem hw).mono fun y hy m => hg ⟨y,m⟩ hy⟩

lemma evalG (s : Scalars O.ring V) (x : X) (hx : x ∈ V) (he : x ∈ e.val.source) :
    ev O e x he (germ O.ring.obj V x hx s) = O.eval V s ⟨x,hx⟩ := by
  obtain ⟨g,hg⟩ := localRep O e s x hx he
  rw [hg.self_of_nhds hx]
  have H := congrArg Filter.Germ.value ((chartGerms O e x he).2.2.choose_spec V hx s g hg)
  change ev O e x he (germ O.ring.obj V x hx s) = g (0 + e.val x) at H
  rwa [zero_add] at H


lemma seriesAtPoint (u : Rn n) (g : Cn n → ℂ) (z : Cn n)
    (hg : u.val = (fun w => g (w+z) : Filter.Germ (𝓝 (0 : Cn n)) ℂ)) :
    ∃ r, HasPolydiscSeries g (coeff n u) z r := by
  obtain ⟨f,h,F⟩ := rep u
  obtain ⟨r,H⟩ := localSeries (f := fun w => g (w+z)) (c := coeff n u)
    ((F.and (Filter.Germ.coe_eq.mp (h.trans hg))).mono fun w hw => hw.2 ▸ hw.1)
  refine ⟨r,powerOfSum fun w hw => ?_⟩
  simpa using H.2 (w-z) (by intro i; simpa using hw i)

lemma mixed (s : Scalars O.ring V) (x : X) (hx : x ∈ V) (he : x ∈ e.val.source)
    (g : Cn n → ℂ) (hg : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ V, O.eval V s ⟨y,hy⟩ = g (e.val y))
    (α : MultiIndex n) :
    mixedDeriv α g (e.val x) = (multiFactorial α : ℂ) *
      coeff n (E O e x he (germ O.ring.obj V x hx s)) α := by
  obtain ⟨_,H⟩ := seriesAtPoint (E O e x he (germ O.ring.obj V x hx s)) g (e.val x)
    ((chartGerms O e x he).2.2.choose_spec V hx s g hg)
  exact (powerMixed H α).2.2.2.2

lemma Econstant (x : X) (he : x ∈ e.val.source) (c : ℂ) :
    E O e x he (OperatorSpec.germScalar O x c) = K n c := by
  apply Subtype.ext
  apply (chartGerms O e x he).2.2.choose_spec ⊤ trivial (OperatorSpec.constant O c) (fun _ => c)
  have H : O.eval ⊤ (OperatorSpec.constant O c) = fun _ => c := by
    unfold OperatorSpec.constant
    generalize_proofs h
    exact h.choose_spec
  exact Eventually.of_forall fun y hy => congrFun H ⟨y,hy⟩

lemma kills (x : X) (he : x ∈ e.val.source) (k : ℕ) (P : OperatorSpec.Action O x)
    (hp : P ∈ OperatorSpec.below k) (u : Rn n) (hu : u ∈ coordIdeal n ^ k) :
    ev O e x he (P ((E O e x he).symm u)) = 0 := by
  induction k generalizing P u with
  | zero =>
    have h : P = 0 := hp
    simp [h]
  | succ k ih =>
    rw [pow_succ] at hu
    obtain ⟨a,ha,rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum
      (coordIdeal n ^ k) coordinateGerm u).mp hu
    simp only [Finsupp.sum,smul_eq_mul,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    let D := E O e x he
    let b := D.symm (coordinateGerm j)
    have hb : ev O e x he b = 0 := by
      change germValue 0 (D (D.symm _)) = _
      rw [RingEquiv.apply_symm_apply]
      rfl
    have h := ih _ (hp b) _ (ha j)
    change ev O e x he (P (b * D.symm (a j)) - b * P (D.symm (a j))) = 0 at h
    rw [map_sub,map_mul (ev O e x he) b,hb,zero_mul,sub_zero] at h
    rw [mul_comm (a j),map_mul D.symm]
    exact h

variable (hU : U ≤ chartDomain e)
include hU in
lemma normal_iff (P : OperatorSpec.operators O U) (a : Coefficients O n p U) :
    Normal O e P.val a ↔ ∀ (x : U) (u : Rn n),
      ev O e x.val (hU x.property) (P.val x ((E O e x.val (hU x.property)).symm u)) =
        ∑ α : Indices n p, O.eval U (a α) x * ((multiFactorial α.val : ℂ) * coeff n u α.val) := by
  constructor
  · intro H x u
    let D := E O e x.val (hU x.property)
    obtain ⟨V,hV,hx,s,hs⟩ := exists_le_germ_eq O.ring.obj (D.symm u) x.property
    let i : V ⟶ U := homOfLE hV
    obtain ⟨t,ht,F⟩ := H i s
    obtain ⟨g,hg⟩ := localRep O e s x.val hx (hU x.property)
    have eq := ht ⟨x.val,hx⟩
    change P.val x (germ O.ring.obj V x.val hx s) = _ at eq
    rw [hs] at eq
    erw [eq,evalG O e t x.val hx (hU x.property),F _ g hg]
    apply Finset.sum_congr rfl
    intro α _
    rw [mixed O e s x.val hx (hU x.property) g hg,hs]
    change _ * (_ * coeff n (D (D.symm u)) _) = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  intro H V i s
  obtain ⟨t,ht⟩ := (operator_regular O P).2 i s
  refine ⟨t,ht,fun x g hg => ?_⟩
  have f := H (i x) (E O e x.val (hU (i x).property) (germ O.ring.obj V x.val x.property s))
  erw [RingEquiv.symm_apply_apply,ht,evalG O e t x.val x.property (hU (i x).property)] at f
  rw [f]
  apply Finset.sum_congr rfl
  intro α _
  rw [mixed O e s x.val x.property (hU (i x).property) g hg]

def holo (U : Opens X) := (O.eval U).range

lemma holoConst (U : Opens X) (c : ℂ) : (fun _ : U => c) ∈ holo O U := by
  refine ⟨O.ring.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op (OperatorSpec.constant O c),?_⟩
  have H : O.eval ⊤ (OperatorSpec.constant O c) = fun _ => c := by
    unfold OperatorSpec.constant
    generalize_proofs h
    exact h.choose_spec
  funext x
  rw [O.res,H]

include hU in
lemma holoLocal (f : U → ℂ)
    (H : ∀ x : U, ∃ (g : Cn n → ℂ) (W : Set (Cn n)), IsOpen W ∧ e.val x.val ∈ W ∧
      HolomorphicOn g W ∧ ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U, f ⟨y,hy⟩ = g (e.val y)) :
    f ∈ holo O U := by
  apply (O.image U f).mpr
  intro x m d hd hx
  obtain ⟨g,W,o,h,F,hg⟩ := H x
  let q := e.val ∘ d.symm
  have D := A.change d e.val hd e.property
  have L := (holomorphicMapIff D.1).mp D
  have ho := L.continuousOn.isOpen_inter_preimage D.1 o
  have he : x.val ∈ e.val.source := hU x.property
  have hm : d x.val ∈ (d.target ∩ d.symm ⁻¹' e.val.source) ∩ q ⁻¹' W :=
    ⟨⟨d.map_source hx,by simpa [d.left_inv hx] using he⟩,by simpa [q,d.left_inv hx] using h⟩
  obtain ⟨r,_,c,hc⟩ := (holomorphicIff ho).mpr
    ((powerDifferentiable F).comp (L.mono Set.inter_subset_left) (fun _ hz => hz.2)) _ hm
  obtain ⟨B,hB,oB,mB⟩ := mem_nhds_iff.mp (inter_mem hg (d.open_source.mem_nhds hx))
  refine ⟨g ∘ q,⟨r,c,hc⟩,⟨B,oB⟩,mB,fun y hy => ?_⟩
  simpa [q,d.left_inv (hB hy).2] using (hB hy).1 y.property

lemma scalarSymm (x : X) (he : x ∈ e.val.source) (c : ℂ) :
    (E O e x he).symm (K n c) = OperatorSpec.germScalar O x c :=
  (E O e x he).symm_apply_eq.mpr (Econstant O e x he c).symm

lemma evalScale {x : X} (he : x ∈ e.val.source) (P : OperatorSpec.Action O x)
    (lin : ∀ c a, P (OperatorSpec.germScalar O x c * a) = OperatorSpec.germScalar O x c * P a)
    (c : ℂ) (u : Rn n) :
    ev O e x he (P ((E O e x he).symm (K n c * u))) =
    c * ev O e x he (P ((E O e x he).symm u)) := by
  rw [map_mul (E O e x he).symm,scalarSymm,lin,map_mul]
  have H : ev O e x he (OperatorSpec.germScalar O x c) = c := by
    change germValue 0 (E O e x he _) = _
    rw [Econstant]
    rfl
  rw [H]

def moments (h : U ≤ chartDomain e) (P : OperatorSpec.operators O U) (u : Rn n) (x : U) :=
  ev O e x.val (h x.property) (P.val x ((E O e x.val (h x.property)).symm u))

lemma centered (h : U ≤ chartDomain e) (P : OperatorSpec.operators O U) (α : MultiIndex n) :
    moments O e h P (monoG α) ∈ holo O U := by
  let Z (s : Scalars O.ring U) (x : U) := E O e x.val (h x.property)
    (germ O.ring.obj U x.val x.property s)
  let good (u : Rn n) := ∀ s : Scalars O.ring U,
    (fun x : U => moments O e h P (u * Z s x) x) ∈ holo O U
  have base : good 1 := by
    intro s
    obtain ⟨t,ht⟩ := (operator_regular O P).2 (𝟙 U) s
    refine ⟨t,funext fun x => ?_⟩
    simp only [one_mul,moments,Z,RingEquiv.symm_apply_apply]
    erw [ht x,evalG O e t x.val x.property (h x.property)]
  have next (u : Rn n) (hu : good u) (j : Fin n) : good (u * coordinateGerm j) := by
    have H : (fun x : U => e.val x.val j) ∈ holo O U :=
      holoLocal O e h _ fun x => ⟨fun z => z j,Set.univ,isOpen_univ,trivial,
        (holomorphicIff isOpen_univ).mpr (by fun_prop),Eventually.of_forall fun _ _ => rfl⟩
    obtain ⟨z,hz⟩ := H
    intro s
    have A := (holo O U).sub_mem (hu (z*s)) ((holo O U).mul_mem
      (show O.eval U z ∈ holo O U from ⟨z,rfl⟩) (hu s))
    convert A using 1
    funext x
    have ez : Z z x = coordinateGerm j + K n (e.val x.val j) := by
      apply Subtype.ext
      exact (chartGerms O e x.val (h x.property)).2.2.choose_spec U x.property z (fun w => w j)
        (Eventually.of_forall fun y hy => congrFun hz ⟨y,hy⟩)
    have em : Z (z*s) x = Z z x * Z s x := by
      unfold Z
      rw [map_mul (germ O.ring.obj U x.val x.property).hom,map_mul]
    simp only [Pi.sub_apply,Pi.mul_apply,em,ez,hz]
    rw [show u * ((coordinateGerm j + K n (e.val x.val j)) * Z s x) =
      u * coordinateGerm j * Z s x + K n (e.val x.val j) * (u * Z s x) by ring]
    unfold moments
    rw [map_add (E O e x.val (h x.property)).symm,map_add,map_add,evalScale O e (h x.property) (P.val x) ((operator_regular O P).1 x),
      add_sub_cancel_right]
  have prod (S : Finset (Fin n)) : good (∏ j ∈ S, coordinateGerm j ^ α j) := by
    induction S using Finset.induction_on with
    | empty => simpa using base
    | @insert j S hj ih =>
      rw [Finset.prod_insert hj,mul_comm]
      generalize α j = k
      induction k with
      | zero => simpa using ih
      | succ k hk => rw [pow_succ,← mul_assoc]; exact next _ hk j
  have H := prod Finset.univ 1
  simpa only [Z,map_one,mul_one,monoG] using H

theorem normalForm : JetSpec.normalForm.{u} := by
  intro X A O n e U h p P
  let M := moments O e h P.val
  have H (α : Indices n p) : ∃ s : Scalars O.ring U, O.eval U s =
      fun x => M (monoG α.val) x * (multiFactorial α.val : ℂ)⁻¹ :=
    (holo O U).mul_mem (centered O e h P.val α.val) (holoConst O U _)
  choose a ha using H
  refine ⟨a,(normal_iff O e h P.val a).mpr ?_,?_⟩
  · intro x u
    have hp : P.val.val x ∈ OperatorSpec.below (p+1) := by
      have t := P.property x
      rwa [show ((p : ℤ)+1).toNat = p+1 by omega] at t
    have eq := kills O e x.val (h x.property) _ _ hp _ (taylor p u)
    simp only [map_sub,map_sum,sub_eq_zero] at eq
    rw [eq]
    apply Finset.sum_congr rfl
    intro α _
    rw [evalScale O e (h x.property) _ ((operator_regular O P.val).1 x),ha]
    change _ * M _ x = M _ x * _ * _
    rw [mul_assoc,inv_mul_cancel_left₀ (factorialNe _),mul_comm]
  intro b hb
  funext α
  apply O.inj
  funext x
  have eq := (normal_iff O e h P.val b).mp hb x (monoG α.val)
  rw [Finset.sum_eq_single α] at eq
  · rw [monoCoeff,ite_eq_left rfl,mul_one] at eq
    rw [ha]
    change _ = ev O e x.val (h x.property) _ * _
    rw [eq,mul_inv_cancel_right₀ (factorialNe _)]
  · intro β _ hn
    simp [monoCoeff,show β.val ≠ α.val from fun h => hn (Subtype.ext h)]
  · simp

def Acts (P : OperatorSpec.Fields O U) : Prop :=
  ∀ {V : Opens X} (i : V ⟶ U) (s : Scalars O.ring V), ∃ t : Scalars O.ring V,
    ∀ x : V, P (i x) (germ O.ring.obj V x.val x.property s) =
      germ O.ring.obj V x.val x.property t

def Linear (P : OperatorSpec.Fields O U) : Prop :=
  ∀ (x : U) (c : ℂ) (a : St O x.val),
    P x (OperatorSpec.germScalar O x.val c * a) = OperatorSpec.germScalar O x.val c * P x a

lemma mulActs (s : Scalars O.ring U) :
    (fun x : U => AddMonoid.End.mulLeft (germ O.ring.obj U x.val x.property s)) ∈
      OperatorSpec.regular O U := by
  constructor
  · intro x c a
    change _ * (_ * a) = _ * (_ * a)
    have hcomm (b d : St O x.val) : b*d = d*b := by
      obtain ⟨B,hb,u,rfl⟩ := exists_germ_eq O.ring.obj b
      obtain ⟨C,hc,v,rfl⟩ := exists_germ_eq O.ring.obj d
      let := holomorphicCommRing O (B ⊓ C)
      rw [← germ_res_apply O.ring.obj (B.infLELeft C) x.val ⟨hb,hc⟩ u,
        ← germ_res_apply O.ring.obj (B.infLERight C) x.val ⟨hb,hc⟩ v,← map_mul,← map_mul,
        mul_comm]
    rw [← mul_assoc,← mul_assoc,hcomm _ (OperatorSpec.germScalar O x.val c)]
  intro V i t
  refine ⟨O.ring.obj.map i.op s * t,fun x => ?_⟩
  rw [map_mul,germ_res_apply]
  rfl

lemma order_of_vanish (h : U ≤ chartDomain e) (k : ℕ) (P : OperatorSpec.Fields O U)
    (reg : P ∈ OperatorSpec.regular O U)
    (H : ∀ (x : U) (a : St O x.val), E O e x.val (h x.property) a ∈ coordIdeal n ^ k →
      ev O e x.val (h x.property) (P x a) = 0) :
    ∀ x : U, P x ∈ OperatorSpec.below k := by
  induction k generalizing U with
  | zero =>
    intro x
    change P x = 0
    ext a
    obtain ⟨V,hV,hx,s,hs⟩ := exists_le_germ_eq O.ring.obj a x.property
    let i : V ⟶ U := homOfLE hV
    obtain ⟨t,ht⟩ := reg.2 i s
    have ht0 : t = 0 := by
      apply O.inj
      funext y
      have hy := H (i y) (germ O.ring.obj V y.val y.property s) (by simp)
      erw [ht,evalG O e t y.val y.property (h (i y).property)] at hy
      simpa using hy
    have eq := ht ⟨x.val,hx⟩
    erw [hs,ht0,map_zero] at eq
    exact eq
  | succ k ih =>
    intro x b
    obtain ⟨V,hV,hx,s,hs⟩ := exists_le_germ_eq O.ring.obj b x.property
    let i : V ⟶ U := homOfLE hV
    let B : OperatorSpec.Fields O V := fun y => AddMonoid.End.mulLeft
      (germ O.ring.obj V y.val y.property s)
    let Q : OperatorSpec.Fields O V := fun y => P (i y)
    have q : Q ∈ OperatorSpec.regular O V := ⟨fun y => reg.1 (i y),fun j => reg.2 (j ≫ i)⟩
    have r : B ∈ OperatorSpec.regular O V := mulActs O s
    let R := OperatorSpec.regular O V
    have T := ih (hV.trans h) (Q * B - B * Q)
      (R.sub_mem (R.mul_mem q r) (R.mul_mem r q))
    suffices H' : ∀ y : V, (Q * B - B * Q) y ∈ OperatorSpec.below k by
      rw [← hs]
      exact H' ⟨x.val,hx⟩
    apply T
    intro y a ha
    let D := E O e y.val (h (i y).property)
    let v := ev O e y.val (h (i y).property)
    let z := germ O.ring.obj V y.val y.property s
    let c := v z
    let w := OperatorSpec.germScalar O y.val c
    have hw : v w = c := by
      change germValue 0 (D w) = c
      unfold D w
      rw [Econstant O e y.val (h (i y).property) c]
      rfl
    have hz : D (z-w) ∈ coordIdeal n ^ 1 := by
      apply mem_pow
      intro α hα
      have h0 : α = 0 := by
        funext j
        have hj := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        exact Nat.eq_zero_of_le_zero (by omega)
      rw [h0,coeff_zero]
      change v (z-w) = _
      rw [map_sub,hw,sub_self]
    have ht := H (i y) ((z-w)*a) (by
      rw [map_mul,pow_succ']
      rw [pow_one] at hz
      exact Ideal.mul_mem_mul hz ha)
    change v (P (i y) ((z-w)*a)) = 0 at ht
    erw [sub_mul,map_sub,reg.1 (i y) c,map_sub,map_mul v w,hw] at ht
    change v (P (i y) (z*a) - z * P (i y) a) = 0
    rw [map_sub,map_mul v z]
    exact ht

abbrev Values (U : Opens X) := (x : U) → St O x.val →+ ℂ

def SmoothValues (L : Values O U) : Prop :=
  ∀ {V : Opens X} (i : V ⟶ U) (s : Scalars O.ring V),
    (fun x : V => L (i x) (germ O.ring.obj V x.val x.property s)) ∈ holo O V

lemma liftValues (h : U ≤ chartDomain e) (L : Values O U) (sm : SmoothValues O L)
    (lin : ∀ (x : U) (c : ℂ) a, L x (OperatorSpec.germScalar O x.val c * a) = c * L x a) :
    ∃ P : OperatorSpec.Fields O U, P ∈ OperatorSpec.regular O U ∧
      ∀ (x : U) a, ev O e x.val (h x.property) (P x a) = L x a := by
  let F := O.ring.obj
  have H (V : Opens X) (i : V ⟶ U) (s : Scalars O.ring V) :
      ∃ t : Scalars O.ring V, ∀ y : V, O.eval V t y = L (i y) (germ F V y.val y.property s) := by
    obtain ⟨t,ht⟩ := sm i s
    exact ⟨t,congrFun ht⟩
  choose T ht using @H
  have res {V W : Opens X} (i : V ⟶ U) (j : W ⟶ V) (s : Scalars O.ring V) :
      F.map j.op (T V i s) = T W (j ≫ i) (F.map j.op s) := by
    apply O.inj
    funext y
    rw [ht,germ_res_apply]
    erw [O.res,ht]
    rfl
  have localS (x : U) (a : St O x.val) :
      ∃ (V : Opens X) (_ : V ⟶ U) (hx : x.val ∈ V) (s : Scalars O.ring V),
        germ F V x.val hx s = a := by
    obtain ⟨V,hV,hx,s,hs⟩ := exists_le_germ_eq F a x.property
    exact ⟨V,homOfLE hV,hx,s,hs⟩
  have tmp := localS
  choose D j m s hs using tmp
  let B (x : U) (a : St O x.val) := germ F (D x a) x.val (m x a) (T _ (j x a) (s x a))
  have act (x : U) {V : Opens X} (i : V ⟶ U) (hx : x.val ∈ V) (t : Scalars O.ring V) :
      B x (germ F V x.val hx t) = germ F V x.val hx (T V i t) := by
    let a := germ F V x.val hx t
    obtain ⟨W,hw,b,c,eq⟩ := germ_eq F x.val (m x a) hx _ t (hs x a)
    apply germ_ext F W hw b c
    rw [res,res,eq]
    rfl
  have add (x : U) (a b : St O x.val) : B x (a+b) = B x a + B x b := by
    let V := D x a ⊓ D x b
    let i := (D x a).infLELeft (D x b) ≫ j x a
    have hx : x.val ∈ V := ⟨m x a,m x b⟩
    let t := F.map ((D x a).infLELeft (D x b)).op (s x a)
    let u := F.map ((D x a).infLERight (D x b)).op (s x b)
    have ea : germ F V x.val hx t = a := (germ_res_apply ..).trans (hs x a)
    have eb : germ F V x.val hx u = b := (germ_res_apply ..).trans (hs x b)
    have et : T V i (t+u) = T V i t + T V i u := by
      apply O.inj
      funext y
      rw [map_add,Pi.add_apply,ht,ht,ht,map_add,map_add]
    conv => lhs; rw [← ea,← eb,← map_add,act x i,et,map_add]
    exact congrArg₂ (· + ·) ((act x i hx t).symm.trans (congrArg (B x) ea))
      ((act x i hx u).symm.trans (congrArg (B x) eb))
  let P : OperatorSpec.Fields O U := fun x => AddMonoidHom.mk' (B x) (add x)
  refine ⟨P,⟨?_,fun {V} i t => ⟨T V i t,fun y => act (i y) i y.property t⟩⟩,?_⟩
  · intro x c a
    obtain ⟨V,i,hx,t,rfl⟩ := localS x a
    let z := F.map (homOfLE (show V ≤ ⊤ from le_top)).op (OperatorSpec.constant O c)
    have ez (y : V) : germ F V y.val y.property z = OperatorSpec.germScalar O y.val c :=
      germ_res_apply ..
    have et : T V i (z*t) = z * T V i t := by
      apply O.inj
      funext y
      erw [map_mul,Pi.mul_apply,ht,ht,map_mul,ez,lin]
      have hv := evalG O e z y.val y.property (h (i y).property)
      erw [ez] at hv
      rw [← hv]
      change _ = germValue 0 (E O e y.val (h (i y).property) _) * _
      rw [Econstant O e y.val (h (i y).property)]
      rfl
    change B x _ = _ * B x _
    erw [← ez ⟨x.val,hx⟩,← map_mul,act x i,et,map_mul,act x i]
  intro x a
  obtain ⟨V,i,hx,t,rfl⟩ := localS x a
  change ev O e x.val (h x.property) (B x _) = _
  erw [act x i,evalG O e (T V i t) x.val hx (h x.property),ht]
  rfl

def valueFamily (h : U ≤ chartDomain e) (a : Coefficients O n p U) : Values O U :=
  fun x => AddMonoidHom.mk' (fun b => ∑ α : Indices n p, O.eval U (a α) x *
    ((multiFactorial α.val : ℂ) * coeff n (E O e x.val (h x.property) b) α.val))
    (by intro b d; simp [mul_add,Finset.sum_add_distrib])

lemma valueApply (h : U ≤ chartDomain e) (a : Coefficients O n p U) (x : U) (b : St O x.val) :
    valueFamily O e h a x b = ∑ α : Indices n p, O.eval U (a α) x *
      ((multiFactorial α.val : ℂ) * coeff n (E O e x.val (h x.property) b) α.val) := rfl

lemma smoothFamily (h : U ≤ chartDomain e) (a : Coefficients O n p U) :
    SmoothValues O (valueFamily O e h a) := by
  intro V i s
  let f (α : Indices n p) (x : V) := (multiFactorial α.val : ℂ) *
    coeff n (E O e x.val (h (i x).property) (germ O.ring.obj V x.val x.property s)) α.val
  have hf (α : Indices n p) : f α ∈ holo O V := by
    apply holoLocal O e (i.le.trans h)
    intro x
    obtain ⟨g,hg⟩ := localRep O e s x.val x.property (h (i x).property)
    obtain ⟨r,H⟩ := seriesAtPoint (E O e x.val (h (i x).property)
      (germ O.ring.obj V x.val x.property s)) g (e.val x.val)
      ((chartGerms O e x.val (h (i x).property)).2.2.choose_spec V x.property s g hg)
    refine ⟨mixedDeriv α.val g,_,SpaceCharts.discOpen _ r,
      fun j => by simpa using r.property j,(powerMixed H α.val).2.2.2.1,?_⟩
    filter_upwards [eventually_eventually_nhds.mpr hg] with y hy m
    exact (mixed O e s y m (h (i ⟨y,m⟩).property) g hy α.val).symm
  have H : (∑ α : Indices n p, O.eval V (O.ring.obj.map i.op (a α)) * f α) ∈ holo O V :=
    (holo O V).sum_mem fun α _ => (holo O V).mul_mem ⟨_,rfl⟩ (hf α)
  convert H using 1
  funext x
  simp only [Finset.sum_apply,Pi.mul_apply,O.res]
  rfl

theorem realization : JetSpec.realization.{u} := by
  intro X A O n e U h p a
  let L := valueFamily O e h a
  have lin (x : U) (c : ℂ) b : L x (OperatorSpec.germScalar O x.val c * b) = c * L x b := by
    simp only [L,valueApply,map_mul,Econstant O e x.val (h x.property) c,scale,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    ring
  obtain ⟨P,reg,hP⟩ := liftValues O e h L (smoothFamily O e h a) lin
  have bound : ∀ x : U, P x ∈ OperatorSpec.below (p+1) := by
    apply order_of_vanish O e h _ P reg
    intro x b hb
    rw [hP]
    simp only [L,valueApply]
    apply Finset.sum_eq_zero
    intro α _
    rw [vanish_pow _ _ hb α.val (Finset.mem_filter.mp α.property).2,mul_zero,mul_zero]
  let Q : OperatorSpec.operators O U := ⟨P,TopCat.PrelocalPredicate.sheafifyOf
    (P := OperatorSpec.bounded O) ⟨reg,p+1,bound⟩⟩
  have hQ : Q ∈ OperatorSpec.filtration O U p := by
    intro x
    rw [show ((p : ℤ)+1).toNat = p+1 by omega]
    exact bound x
  have N : Normal O e Q.val a := by
    apply (normal_iff O e h Q a).mpr
    intro x u
    change ev O e x.val (h x.property) (P x _) = _
    rw [hP]
    simp only [L,valueApply,RingEquiv.apply_symm_apply]
  refine ⟨⟨Q,hQ⟩,N,?_⟩
  intro B hb
  apply Subtype.ext
  apply Subtype.ext
  funext x
  apply AddMonoidHom.ext
  intro b
  obtain ⟨V,hV,hx,s,rfl⟩ := exists_le_germ_eq O.ring.obj b x.property
  let i : V ⟶ U := homOfLE hV
  obtain ⟨t,ht,ft⟩ := hb i s
  obtain ⟨u,hu,fu⟩ := N i s
  have eq : t = u := by
    apply O.inj
    funext y
    obtain ⟨g,hg⟩ := localRep O e s y.val y.property (h (i y).property)
    rw [ft y g hg,fu y g hg]
  subst t
  exact (ht ⟨x.val,hx⟩).trans (hu ⟨x.val,hx⟩).symm

lemma oneStep (j : Fin n) (g : Cn n → ℂ) :
    mixedDeriv (step j) g = coordinateDeriv j g := by
  let f := fun (a : Cn n → ℂ) (k : Fin n) => (coordinateDeriv k)^[step j k] a
  have skip (l : List (Fin n)) (h : j ∉ l) (a : Cn n → ℂ) : l.foldl f a = a := by
    induction l generalizing a with
    | nil => rfl
    | cons k l ih =>
      simp only [List.mem_cons,not_or] at h
      rw [List.foldl_cons,ih h.2]
      simp [f,step,Ne.symm h.1]
  obtain ⟨s,t,h⟩ := List.mem_iff_append.mp (List.mem_finRange j)
  have H := List.nodup_finRange n
  rw [h,List.nodup_append] at H
  have hs : j ∉ s := fun m => H.2.2 j m j (by simp) rfl
  change (List.finRange n).foldl f g = _
  rw [h,List.foldl_append,skip s hs,List.foldl_cons,skip t H.2.1.notMem]
  simp [f,step]

lemma degreeZero (α : MultiIndex n) (h : ∑ j, α j = 0) : α = 0 := by
  funext j
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (α i))).mp h j
    (Finset.mem_univ j)

lemma low (α : MultiIndex n) (h : ∑ j, α j < 2) :
    α = 0 ∨ ∃ j, α = step j := by
  by_cases h0 : α = 0
  · exact Or.inl h0
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h0
  have l : step j ≤ α := step_le.mpr (Nat.pos_of_ne_zero hj)
  have E := deg_step (α - step j) j
  have eq : α - step j + step j = α := by ext i; exact Nat.sub_add_cancel (l i)
  rw [eq] at E
  rw [degreeZero (α-step j) (by omega),zero_add] at eq
  exact Or.inr ⟨j,eq.symm⟩

def linearPart (ζ : Cn n) : Rn n := ∑ j, K n (ζ j) * coordinateGerm j

lemma linearCoeff (ζ : Cn n) (j : Fin n) :
    coeff n (linearPart ζ) (step j) = ζ j := by
  have eq (i : Fin n) : coordinateGerm i = monoG (step i) := by
    simp [monoG,step]
  simp only [linearPart,map_sum,Finset.sum_apply,scale,eq,monoCoeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    have ne : step j ≠ step i := by
      intro H
      simpa [step,Ne.symm hi] using congrFun H j
    simp [ne]
  · simp

lemma facStep (α : MultiIndex n) (j : Fin n) :
    multiFactorial (α + step j) = (α j + 1) * multiFactorial α := by
  unfold multiFactorial
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul Finset.univ (fun i => (α i).factorial) (Finset.mem_univ j)]
  have eq : ∏ i ∈ Finset.univ.erase j, ((α + step j) i).factorial =
      ∏ i ∈ Finset.univ.erase j, (α i).factorial := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [step,(Finset.mem_erase.mp hi).1]
  rw [eq]
  simp [step,Nat.factorial_succ]
  ring

lemma powStep (ζ : Cn n) (α : MultiIndex n) (j : Fin n) :
    multiPow ζ (α + step j) = multiPow ζ α * ζ j := by
  simp only [multiPow,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  simp [step]

lemma powJet (u : Rn n) (ζ : Cn n) (h0 : germValue 0 u = 0)
    (h1 : ∀ j, coeff n u (step j) = ζ j) (k : ℕ) (α : MultiIndex n)
    (ha : ∑ j, α j = k) :
    (multiFactorial α : ℂ) * coeff n (u ^ k) α = (k.factorial : ℂ) * multiPow ζ α := by
  have hu : u ∈ coordIdeal n := by
    suffices H : u ∈ coordIdeal n ^ 1 by simpa using H
    apply mem_pow
    intro β hb
    rw [degreeZero β (by omega),coeff_zero,h0]
  have hv : u - linearPart ζ ∈ coordIdeal n ^ 2 := by
    apply mem_pow
    intro β hb
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    rcases low β hb with rfl | ⟨j,rfl⟩
    · rw [coeff_zero,coeff_zero,h0]
      simp only [linearPart,map_sum,map_mul]
      exact (Finset.sum_eq_zero fun i _ => mul_zero (germValue 0 (K n (ζ i)))).symm
    rw [h1,linearCoeff]
  induction k generalizing α with
  | zero =>
    rw [degreeZero α ha,pow_zero,coeff_zero,map_one]
    simp [multiFactorial,multiPow]
  | succ k ih =>
    have zero := vanish_pow (k+2) (u^k * (u-linearPart ζ))
      (by rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu k) hv) α (by omega)
    rw [mul_sub,map_sub,Pi.sub_apply,sub_eq_zero] at zero
    rw [pow_succ,zero,linearPart,Finset.mul_sum,map_sum,Finset.sum_apply,Finset.mul_sum]
    calc
      _ = ∑ j, (α j : ℂ) * ((k.factorial : ℂ) * multiPow ζ α) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc,mul_comm (u^k),coeff_mul]
        split
        · rename_i l
          let β := α - step j
          have eq : β + step j = α := by ext i; exact Nat.sub_add_cancel (l i)
          have hb := deg_step β j
          rw [eq] at hb
          have I := ih β (by omega)
          rw [scale]
          change _ * (_ * coeff n (u^k) β) = _
          have fj : α j = β j + 1 := by rw [← eq]; simp [step]
          rw [fj,← eq,facStep,powStep,Nat.cast_mul]
          rw [← mul_assoc, mul_right_comm _ (ζ j),mul_assoc _ _ (coeff n (u^k) β)]
          rw [I]
          ring
        · rename_i l
          rw [step_le] at l
          simp [show α j = 0 by omega]
      _ = _ := by rw [← Finset.sum_mul,← Nat.cast_sum,ha,Nat.factorial_succ]; push_cast; ring

lemma topTest (h : U ≤ chartDomain e) (P : OperatorSpec.operators O U)
    (a : Coefficients O n p U) (ha : Normal O e P.val a) (x : U)
    (s : Scalars O.ring U) (g : Cn n → ℂ)
    (hg : ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U, O.eval U s ⟨y,hy⟩ = g (e.val y))
    (h0 : g (e.val x.val) = 0) (L : Cn n →L[ℂ] ℂ)
    (hL : HasFDerivAt g L (e.val x.val)) :
    ev O e x.val (h x.property) (P.val x ((germ O.ring.obj U x.val x.property s)^p)) =
      (p.factorial : ℂ) * topValue O a x (fun j => L (Pi.single j 1)) := by
  let D := E O e x.val (h x.property)
  let u := D (germ O.ring.obj U x.val x.property s)
  let ζ : Cn n := fun j => L (Pi.single j 1)
  have zero : germValue 0 u = 0 :=
    (evalG O e s x.val x.property (h x.property)).trans ((hg.self_of_nhds x.property).trans h0)
  have first (j : Fin n) : coeff n u (step j) = ζ j := by
    have q := mixed O e s x.val x.property (h x.property) g hg (step j)
    rw [oneStep,Power.coord hL] at q
    have fac : multiFactorial (step j) = 1 := by simp [multiFactorial,step]; intro i; split <;> decide
    rw [fac,Nat.cast_one,one_mul] at q
    exact q.symm
  have hu : u ∈ coordIdeal n := by
    suffices H : u ∈ coordIdeal n ^ 1 by simpa using H
    apply mem_pow
    intro β hb
    rw [degreeZero β (by omega),coeff_zero,zero]
  have eq := (normal_iff O e h P a).mp ha x (u^p)
  have ep : D.symm (u^p) = (germ O.ring.obj U x.val x.property s)^p := by
    unfold u
    rw [map_pow D.symm,RingEquiv.symm_apply_apply]
  rw [ep] at eq
  rw [eq,topValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  split
  · rename_i l
    rw [powJet u ζ zero first p α.val l]
    exact mul_left_comm _ _ _
  rename_i ne
  have lt : ∑ j, α.val j < p := by
    have b : ∑ j, α.val j < p+1 := (Finset.mem_filter.mp α.property).2
    omega
  rw [vanish_pow p _ (Ideal.pow_mem_pow hu p) _ lt,mul_zero,mul_zero,mul_zero]

def pairMap (ζ : Cn n) : Cn n →L[ℂ] ℂ := ∑ j, ζ j • ContinuousLinearMap.proj j

lemma pairApply (ζ z : Cn n) : pairMap ζ z = cotangentPairing ζ z := by
  simp [pairMap,cotangentPairing]

lemma pairSingle (ζ : Cn n) (j : Fin n) : pairMap ζ (Pi.single j 1) = ζ j := by
  simp [pairApply,cotangentPairing,Pi.single_apply]

theorem transformation : JetSpec.transformation.{u} := by
  intro X A O n m e d U h p P a b ha hb x ζ
  have he : U ≤ chartDomain e := h.trans inf_le_left
  have hd : U ≤ chartDomain d := h.trans inf_le_right
  let L := pairMap ζ
  let g := fun z => L z - L (d.val x.val)
  have G (z : Cn m) : HasFDerivAt g L z := L.hasFDerivAt.sub_const _
  have H : (fun y : U => g (d.val y.val)) ∈ holo O U := by
    apply holoLocal O d hd
    intro y
    exact ⟨g,Set.univ,isOpen_univ,trivial,(holomorphicIff isOpen_univ).mpr
      (fun z _ => (G z).differentiableAt.differentiableWithinAt),
      Eventually.of_forall fun _ _ => rfl⟩
  obtain ⟨s,hs⟩ := H
  have D := topTest O d hd P.val b hb x s g
    (Eventually.of_forall fun y hy => congrFun hs ⟨y,hy⟩) (sub_self _) L (G _)
  rw [show (fun j => L (Pi.single j 1)) = ζ from funext (pairSingle ζ)] at D
  let q := d.val ∘ e.val.symm
  have hx : x.val ∈ e.val.source := he x.property
  have hy : x.val ∈ d.val.source := hd x.property
  have changeH := A.change e.val d.val e.property d.property
  have mem : e.val x.val ∈ e.val.target ∩ e.val.symm ⁻¹' d.val.source :=
    ⟨e.val.map_source hx,by simpa [e.val.left_inv hx] using hy⟩
  have diff : DifferentiableAt ℂ q (e.val x.val) :=
    ((holomorphicMapIff changeH.1).mp changeH).differentiableAt (changeH.1.mem_nhds mem)
  have hg : ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U, O.eval U s ⟨y,hy⟩ = (g ∘ q) (e.val y) := by
    filter_upwards [e.val.eventually_left_inverse hx] with y h' hY
    simp [hs,q,h']
  have zero : (g ∘ q) (e.val x.val) = 0 := by simp [g,q,e.val.left_inv hx]
  have B := topTest O e he P.val a ha x s (g ∘ q) hg zero _
    ((G _).comp _ diff.hasFDerivAt)
  have eq : (fun j => (L.comp (fderiv ℂ q (e.val x.val))) (Pi.single j 1)) =
      cotangentChange e d ⟨x.val,h x.property⟩ ζ := funext fun j => pairApply _ _
  rw [eq] at B
  apply mul_left_cancel₀ (show (p.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero p)
  rw [← B,← D]
  obtain ⟨V,hV,t,ht⟩ := exists_germ_eq O.ring.obj
    (P.val.val x ((germ O.ring.obj U x.val x.property s)^p))
  rw [← ht,evalG O e t x.val hV (he x.property),evalG O d t x.val hV (hd x.property)]

end JointExpansions.AN19.Jets

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TRO04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Tropical
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LaurentCompletion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TateResidue
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace GeoVolumeTwo.TRO04
open Toric Trop TRO04Types AddMonoidAlgebra UniformSpace Gauss
open scoped Classical
open private scaleCancel scaleSingle from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Tropical
universe u
variable {K : Type u} [Field K] (v : RealVal K) {n : ℕ}

lemma onto (x : Fin n → Kˣ) : Function.Surjective (rescale x) :=
  fun f => ⟨_, scaleCancel x f⟩

lemma reduceOnto : Function.Surjective (reduce v (n := n)) := by
  intro f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ h k =>
    obtain ⟨p,rfl⟩ := h
    obtain ⟨q,rfl⟩ := k
    exact ⟨p+q,map_add _ _ _⟩
  | single m c =>
    obtain ⟨b,rfl⟩ := IsLocalRing.residue_surjective c
    exact ⟨single m b, mapRingHom_single ..⟩

lemma imageEq (x : Fin n → Kˣ) (I : Ideal (CoordLaurent K n)) :
    (initialIdeal v x I : Set _) = reductions v x I := by
  let J := Ideal.map (reduce v) (Ideal.comap (extend v) (Ideal.map (rescale x) I))
  have e : (J : Set _) = reductions v x I := by
    ext g
    simp only [J, SetLike.mem_coe, Ideal.mem_map_iff_of_surjective _ (reduceOnto v),
      Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ (onto x), reductions, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p,⟨f,hf,h⟩,rfl⟩
      exact ⟨p,rfl,f,hf,h.symm⟩
    · rintro ⟨p,rfl,f,hf,h⟩
      exact ⟨p,⟨f,hf,h.symm⟩,rfl⟩
  rw [initialIdeal, ← e, Ideal.span_eq]

def cost (f : CoordLaurent K n) (w : Fin n → ℝ) (m : Exponents n) :=
  -WithZero.log (v (f.coeff m)) + pairing w m

lemma weightCost (f : CoordLaurent K n) (w : Fin n → ℝ) {m : Exponents n}
    (hm : m ∈ f.coeff.support) : weight v f w m = ↑(cost v f w m) := by
  simp [weight,nu,Finsupp.mem_support_iff.mp hm,cost]

lemma termValue (x : Fin n → Kˣ) (f : CoordLaurent K n) {m : Exponents n}
    (hm : m ∈ f.coeff.support) :
    v (f.coeff m * ∏ i, ((x i ^ m i : Kˣ) : K)) =
      WithZero.exp (-cost v f (vector v x) m) := by
  rw [map_mul,map_prod,cost,neg_add,neg_neg,WithZero.exp_add,
    WithZero.exp_log (v.ne_zero_iff.mpr (Finsupp.mem_support_iff.mp hm))]
  congr 1
  unfold Trop.pairing
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,neg_add,WithZero.exp_add,ih,
      Units.val_zpow_eq_zpow_val,map_zpow₀]
    simp [vector,unitValue,mul_comm, ← zsmul_eq_mul]
    rw [WithZero.exp_zsmul, WithZero.exp_log (v.ne_zero_iff.mpr (x i).ne_zero)]

lemma coeffScale (x : Fin n → Kˣ) (f : CoordLaurent K n) (m : Exponents n) :
    (rescale x f).coeff m = f.coeff m * ∏ i, ((x i ^ m i : Kˣ) : K) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k,add_mul]
  | single j a =>
    rw [scaleSingle]
    by_cases h : j = m <;> simp [h]

lemma activeCost (f : CoordLaurent K n) (w : Fin n → ℝ) {m : Exponents n}
    (hm : m ∈ f.coeff.support) :
    m ∈ active v f w ↔ ∀ j ∈ f.coeff.support, cost v f w m ≤ cost v f w j := by
  simp only [active,Set.mem_ofPred_eq,hm,true_and]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [weightCost v f w hm,weightCost v f w hj, WithTop.coe_le_coe]

lemma zeroTie (x : Fin n → Kˣ) (f : CoordLaurent K n) (hne : f ≠ 0)
    (hz : eval K x f = 0) : vector v x ∈ tieLocus v f := by
  have hs : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hne (AddMonoidAlgebra.ext h)
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image _ (cost v f (vector v x)) hs
  have ha := (activeCost v f (vector v x) hm).mpr hmin
  by_contra hn
  let t := fun j : Exponents n => f.coeff j * ∏ i, ((x i ^ j i : Kˣ) : K)
  have he : ∑ j ∈ f.coeff.support, t j = 0 := hz
  have eq := v.map_sum_eq_of_lt (f := t) hm (by
    intro j hj
    obtain ⟨hj,hjm⟩ := Finset.mem_sdiff.mp hj
    dsimp [t]
    rw [termValue v x f hj,termValue v x f hm,WithZero.exp_lt_exp,neg_lt_neg_iff]
    exact lt_of_not_ge fun h => hn ⟨j,(activeCost v f _ hj).mpr
      (fun i hi => h.trans (hmin i hi)),m,ha,by simpa using hjm⟩)
  rw [he,map_zero] at eq
  exact WithZero.exp_ne_zero ((termValue v x f hm).symm.trans eq.symm)

lemma closedTie (f : CoordLaurent K n) : IsClosed (tieLocus v f) := by
  let S := fun m => {w | m ∈ active v f w}
  have hc (m) (hm : m ∈ f.coeff.support) : IsClosed (S m) := by
    have e : S m = ⋂ j ∈ f.coeff.support, {w | cost v f w m ≤ cost v f w j} := by
      ext w
      simp [S,activeCost v f w hm]
    rw [e]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by unfold cost Trop.pairing; fun_prop) (by unfold cost Trop.pairing; fun_prop)
  have e : tieLocus v f = ⋃ m ∈ f.coeff.support, ⋃ j ∈ f.coeff.support,
      S m ∩ S j ∩ { _w | m ≠ j } := by
    ext w
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m,hm,j,hj,h⟩
      exact ⟨m,hm.1,j,hj.1,⟨hm,hj⟩,h⟩
    · rintro ⟨m,_,j,_,⟨hm,hj⟩,h⟩
      exact ⟨m,hm,j,hj,h⟩
  rw [e]
  exact isClosed_biUnion_finset fun m hm => isClosed_biUnion_finset fun j hj =>
    ((hc m hm).inter (hc j hj)).inter (by by_cases h : m = j <;> simp [h])

lemma properIff (x : Fin n → Kˣ) (I : Ideal (CoordLaurent K n)) :
    initialIdeal v x I ≠ ⊤ ↔ noMonomial v x I := by
  constructor
  · intro h m c hc hm
    apply h
    apply (Ideal.eq_top_iff_one _).mpr
    have e := (initialIdeal v x I).mul_mem_left (single (-m) c⁻¹) hm
    rwa [single_mul_single,neg_add_cancel,inv_mul_cancel₀ hc,← one_def] at e
  · intro h e
    exact h 0 1 one_ne_zero (by rw [e]; trivial)

lemma tieProper (x : Fin n → Kˣ) (I : Ideal (CoordLaurent K n))
    (h : vector v x ∈ ties v I) : initialIdeal v x I ≠ ⊤ := by
  intro ht
  have hr : 1 ∈ reductions v x I := by rw [← imageEq,ht]; trivial
  obtain ⟨p,hp,f,hf,he⟩ := hr
  have hc (j : Exponents n) :
      v ((rescale x f).coeff j) < 1 ↔ j ≠ 0 := by
    rw [← he,extend,coeff_mapRingHom]
    change v (p.coeff j : K) < 1 ↔ _
    rw [← v.mem_maximalIdeal_iff, ← IsLocalRing.residue_eq_zero_iff]
    have eq := congrArg (fun q : CoordLaurent (residueField v) n => q.coeff j) hp
    dsimp only [Trop.reduce] at eq
    rw [coeff_mapRingHom,one_def,coeff_single,Finsupp.single_apply] at eq
    rw [eq]
    by_cases hj : j = 0 <;> simp [hj,eq_comm]
  have h0 : 1 ≤ v ((rescale x f).coeff 0) := le_of_not_gt fun hh => (hc 0).mp hh rfl
  have hm : (0 : Exponents n) ∈ f.coeff.support := by
    by_contra hn
    rw [coeffScale,Finsupp.notMem_support_iff.mp hn,zero_mul,map_zero] at h0
    exact zero_lt_one.not_ge h0
  have hn : f ≠ 0 := by intro e; simp [e] at hm
  simp only [ties,Set.mem_iInter] at h
  have hu (j) (hj : j ∈ active v f (vector v x)) : j = 0 := by
    by_contra hne
    have hl := ((hc j).mpr hne).trans_le h0
    rw [coeffScale,coeffScale,termValue v x f hj.1,termValue v x f hm,
      WithZero.exp_lt_exp,neg_lt_neg_iff] at hl
    exact hl.not_ge ((activeCost v f _ hj.1).mp hj 0 hm)
  obtain ⟨i,hi,j,hj,hij⟩ := h f hf hn
  exact hij ((hu i hi).trans (hu j hj).symm)

def character (φ : CoordLaurent K n →+* K) : Multiplicative (Exponents n) →* K where
  toFun m := φ (single m.toAdd 1)
  map_one' := map_one φ
  map_mul' a b := by simp [← map_mul]

abbrev basisExp (i : Fin n) : Exponents n := Pi.single i 1

def point (φ : CoordLaurent K n →+* K) (i : Fin n) : Kˣ :=
  Units.mkOfMulEqOne (φ (single (basisExp i) 1)) (φ (single (-basisExp i) 1))
    (by rw [← map_mul,single_mul_single,add_neg_cancel,one_mul,← one_def,map_one])

lemma evalPoint (φ : CoordLaurent K n →+* K) (hc : ∀ c, φ (single 0 c) = c)
    (x : Fin n → Kˣ) (f : CoordLaurent K n) :
    eval K (x * point φ) f = φ (rescale x f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,h,k,map_add,map_add]
  | single m a =>
    have hd : (∏ i, Multiplicative.ofAdd (basisExp i) ^ m i) = Multiplicative.ofAdd m := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_prod, toAdd_zpow]
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [basisExp]
      · intro j _ hj
        simp [basisExp,Pi.single_eq_of_ne hj.symm]
      · simp
    have hm := congrArg (character φ) hd
    rw [map_prod] at hm
    simp only [map_zpow] at hm
    change (∏ i, ((point φ i : K) ^ m i)) = φ (single m 1) at hm
    rw [scaleSingle]
    have hs (b : K) : φ (single m b) = b * φ (single m 1) := by
      conv_rhs => lhs; rw [← hc b]
      rw [← map_mul,single_mul_single,zero_add,mul_one]
    rw [hs,← hm]
    simp [eval,evalOver,monomialValue,mul_zpow,Finset.prod_mul_distrib,
      Units.val_zpow_eq_zpow_val,mul_assoc]

open LaurentTypes

lemma diffPos (i : Fin n) :
    difference (n := n) (Pi.single (Fin.castAdd n i) 1) = basisExp i := by
  funext j
  have h : Fin.natAdd n j ≠ Fin.castAdd n i := by
    intro e
    have ee : n + j.val = i.val := congrArg Fin.val e
    omega
  unfold difference
  rw [Pi.single_eq_of_ne h]
  simp [basisExp,Pi.single_apply,(Fin.castAdd_injective n n).eq_iff]

lemma diffNeg (i : Fin n) :
    difference (n := n) (Pi.single (Fin.natAdd n i) 1) = -basisExp i := by
  funext j
  have h : Fin.castAdd n j ≠ Fin.natAdd n i := by
    intro e
    have ee : j.val = n + i.val := congrArg Fin.val e
    omega
  unfold difference
  rw [Pi.single_eq_of_ne h]
  simp [basisExp,Pi.single_apply]

lemma scaleOne (f : CoordLaurent K n) : rescale 1 f = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,h,k]
  | single m c => rw [scaleSingle]; simp

lemma atOrigin (x : Fin n → Kˣ) (I : Ideal (CoordLaurent K n)) :
    initialIdeal v 1 (Ideal.map (rescale x) I) = initialIdeal v x I := by
  apply SetLike.coe_injective
  rw [imageEq,imageEq]
  ext g
  simp only [reductions,Set.mem_ofPred_eq,scaleOne,Ideal.mem_map_iff_of_surjective _ (onto x)]
  constructor
  · rintro ⟨p,rfl,_,⟨f,hf,rfl⟩,he⟩
    exact ⟨p,rfl,f,hf,he⟩
  · rintro ⟨p,rfl,f,hf,he⟩
    exact ⟨p,rfl,_,⟨f,hf,rfl⟩,he⟩

section Analytic
variable {L : Type u} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CompleteSpace L] [IsAlgClosed L]

lemma boundedPoint (J : Ideal (CoordLaurent L n))
    (h : Ideal.map (Completion.coeRingHom : CoordLaurent L n →+* RestrictedLaurent L n) J ≠ ⊤) :
    ∃ φ : CoordLaurent L n →+* L, (∀ c, φ (single 0 c) = c) ∧
      (∀ f ∈ J, φ f = 0) ∧ ∀ i, ‖(point φ i : L)‖ ≤ 1 ∧ ‖((point φ i)⁻¹ : Lˣ).val‖ ≤ 1 := by
  obtain ⟨M,hM,hJM⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨π,hπ,_,hs,_⟩ := LaurentCompletion.presentation L n
  obtain ⟨e,he⟩ := TateResidue.coordinates L _ _ π hs M
  let ψ := e.toAlgHom.comp (Ideal.Quotient.mkₐ L M)
  let φ : CoordLaurent L n →+* L := ψ.toRingHom.comp Completion.coeRingHom
  refine ⟨φ,fun c => ψ.commutes c,?_,?_⟩
  · intro f hf
    change e (Ideal.Quotient.mk M (Completion.coeRingHom f)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJM (Ideal.mem_map_of_mem _ hf)),map_zero]
  · have hb (j : Fin (n+n)) :
        ‖φ (single (difference (n := n) (Pi.single j 1)) 1)‖ ≤ 1 := by
      specialize he j
      unfold TateDivision.X TateDivision.mon at he
      rw [hπ] at he
      exact he
    intro i
    have a := hb (Fin.castAdd n i)
    have b := hb (Fin.natAdd n i)
    rw [diffPos] at a
    rw [diffNeg] at b
    exact ⟨a,b⟩

omit [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] in
lemma unitNormValue (v : RealVal L) (hv : ∀ a, v a < 1 ↔ ‖a‖ < 1)
    (z : Lˣ) (hz : ‖(z : L)‖ ≤ 1 ∧ ‖(↑z⁻¹ : L)‖ ≤ 1) : v z = 1 := by
  have h (a : Lˣ) (ha : ‖(↑a⁻¹ : L)‖ ≤ 1) : 1 ≤ v a := by
    by_contra! hh
    have ht := (hv _).mp hh
    rw [Units.val_inv_eq_inv_val,norm_inv] at ha
    exact (one_lt_inv₀ (norm_pos_iff.mpr a.ne_zero) |>.mpr ht).not_ge ha
  have hi := h z⁻¹ (by simpa using hz.1)
  rw [Units.val_inv_eq_inv_val,map_inv₀,one_le_inv₀ (pos_of_ne_zero
    (v.ne_zero_iff.mpr z.ne_zero))] at hi
  exact le_antisymm hi (h z hz.2)

lemma liftPoint (v : RealVal L) (hv : ∀ a, v a < 1 ↔ ‖a‖ < 1)
    (x : Fin n → Lˣ) (I : Ideal (CoordLaurent L n)) (h : initialIdeal v x I ≠ ⊤) :
    vector v x ∈ values v I := by
  rw [← atOrigin] at h
  obtain ⟨φ,hc,hz,hb⟩ := boundedPoint _ (LaurentCompletion.proper L v hv n _ h)
  refine ⟨x * point φ,fun f hf => ?_,?_⟩
  · rw [evalPoint φ hc]
    exact hz _ (Ideal.mem_map_of_mem _ hf)
  · funext i
    simp [vector,unitValue,unitNormValue v hv _ (hb i)]
end Analytic

lemma valuesSubset (I : Ideal (CoordLaurent K n)) : values v I ⊆ ties v I := by
  rintro _ ⟨x,hx,rfl⟩
  simp only [ties,Set.mem_iInter]
  exact fun f hf hn => zeroTie v x f hn (hx f hf)

lemma vectorOnto (hv : valueGroup v = Set.univ) :
    Function.Surjective (vector v (n := n)) := by
  intro w
  have h (i : Fin n) : ∃ z : Kˣ, unitValue v z = w i := by
    change w i ∈ valueGroup v
    rw [hv]
    trivial
  choose x hx using h
  exact ⟨x, funext hx⟩

theorem lifting : TRO04Types.lifting.{u} := by
  intro K _ _ _ _ v hv hg n I
  have hp (x : Fin n → Kˣ) : noMonomial v x I ↔ vector v x ∈ ties v I :=
    (properIff v x I).symm.trans
      ⟨fun h => valuesSubset v I (liftPoint v hv x I h), tieProper v x I⟩
  have he : values v I = ties v I := by
    apply Set.Subset.antisymm (valuesSubset v I)
    intro w hw
    obtain ⟨x,rfl⟩ := vectorOnto v hg w
    exact liftPoint v hv x I (tieProper v x I hw)
  have hm : {w | ∀ x, vector v x = w → noMonomial v x I} = ties v I := by
    ext w
    obtain ⟨y,rfl⟩ := vectorOnto v hg w
    exact ⟨fun h => (hp y).mp (h y rfl), fun h x e => (hp x).mpr (e.symm ▸ h)⟩
  refine ⟨fun x => ⟨imageEq v x I,hp x⟩,he.trans hm.symm,hm,?_⟩
  rw [he,ties]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => closedTie v f

end GeoVolumeTwo.TRO04

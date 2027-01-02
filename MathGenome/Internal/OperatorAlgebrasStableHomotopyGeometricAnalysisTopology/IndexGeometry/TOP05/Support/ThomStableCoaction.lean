import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomStableCoaction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomWordAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorGradedModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Products
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomShufflePairing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomBlockCartan

noncomputable section
namespace IndexGeometry.TOP05.ThomStableCoaction
open ThomStableCoactionSpec ThomComoduleSpec ThomLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {p : ℕ}

open PowerSeries in
lemma mapSplit {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)
    (x : ℕ → K) (n : ℕ) :
    f (splitMap p x n) = splitMap p (f ∘ x) n := by
  have h (q : ℕ → Prop) : PowerSeries.map f (strict (part q x)) =
      strict (part q (f ∘ x)) := by
    unfold strict
    rw [map_mul, map_X]
    congr 1
    ext i
    rw [coeff_map]
    cases i with
    | zero => simp [unitSeries]
    | succ i => by_cases e : q i <;> simp [unitSeries,part,e]
  have hd : HasSubst (strict (part (special p) x)) :=
    .of_constantCoeff_zero (show constantCoeff (strict (part (special p) x)) = 0 by simp [strict])
  unfold splitMap compose
  rw [← coeff_map]
  apply congrArg (coeff (n+2))
  refine (map_subst (h := f) hd _).trans ?_
  exact congrArg₂ (fun a b : L⟦X⟧ => b.subst a) (h _) (h _)

open MvPolynomial
lemma evalSplit {K : Type} [CommRing K] [Algebra (ZMod p) K] (x : ℕ → K) (f : Poly p) :
    aeval x (splitHom p f) = aeval (splitMap p x) f := by
  have e : (aeval x).comp (splitHom p) = aeval (splitMap p x) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,splitHom,aeval_X,aeval_X]
    have hx : (aeval x : Poly p →ₐ[ZMod p] K).toRingHom ∘ X = x :=
      funext fun i => aeval_X x i
    exact (mapSplit (p := p) (aeval x : Poly p →ₐ[ZMod p] K).toRingHom X i).trans
      (by rw [hx])
  exact DFunLike.congr_fun e f

def scales (k : ℕ) (f : Poly p) : Prop :=
  ∀ (K : Type) [CommRing K] [Algebra (ZMod p) K] (r : K) (x : ℕ → K),
    aeval (scale r x) f = r^k * aeval x f

lemma scaleMono {K : Type} [CommRing K] [Algebra (ZMod p) K] (r : K) (x : ℕ → K)
    (m : ThomHomologySpec.Exp) (s : ZMod p) :
    aeval (scale r x) (monomial m s) =
      r ^ ThomHomologySpec.weight m * aeval x (monomial m s) := by
  simp only [aeval_monomial,scale,Finsupp.prod,ThomHomologySpec.weight,Finsupp.sum,
    mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

lemma scales_iff (k : ℕ) (f : Poly p) : scales k f ↔ f ∈ homogeneous p k := by
  rw [homogeneous,mem_restrictSupport_iff]
  constructor
  · intro h m hm
    let x : ℕ → Polynomial (Poly p) := fun i => Polynomial.C (X i)
    have ex (g : Poly p) : aeval x g = Polynomial.C g := by
      have H : (aeval x : Poly p →ₐ[ZMod p] Polynomial (Poly p)) =
          Polynomial.CAlgHom := by
        apply algHom_ext
        intro i
        rw [aeval_X]
        rfl
      rw [H]; rfl
    have e := h (Polynomial (Poly p)) Polynomial.X x
    rw [ex,mul_comm, f.as_sum, map_sum] at e
    simp only [scaleMono,ex] at e
    have t := congrArg (fun g : Polynomial (Poly p) => g.coeff k) e
    simp only [Polynomial.finsetSum_coeff, mul_comm (Polynomial.X ^ _) (Polynomial.C _),
      Polynomial.coeff_C_mul_X_pow, ite_true, ← f.as_sum] at t
    have v := congrArg (fun g : Poly p => g.coeff m) t
    change ThomHomologySpec.weight m = k
    by_contra hn
    have hm' : m ∈ f.support := hm
    apply mem_support_iff.mp hm'
    rw [← v, coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    split
    · rw [coeff_monomial]
      split <;> first | rfl | subst i; simp_all
    · simp
  · intro h K _ _ r x
    rw [f.as_sum,map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [scaleMono,show ThomHomologySpec.weight i = k from h hi]

theorem coordinates (sp : splitting) (gr : graded) (re : residues) (co : coinvariants) :
    ThomStableCoactionSpec.coordinates := by
  intro p hp
  obtain ⟨e,he,hr⟩ := re p
  have he' (f : Poly p) : e f = splitHom p f := DFunLike.congr_fun he f
  refine ⟨e,he,hr,fun f => by rw [he']; exact co p hp f,?_⟩
  intro k f
  rw [he',← scales_iff,← scales_iff]
  constructor
  · intro h K _ _ r x
    rw [evalSplit,evalSplit,gr]
    exact h K r _
  · intro h K _ _ r x
    obtain ⟨y,rfl⟩ := (sp p hp).2 K |>.surjective x
    simpa only [evalSplit,gr p K r y] using h K r y

lemma chart (poly : polynomialThom) {A : Utower} {R : ThomRingSpec.Ring A}
    (c : RankOneSpec.Coordinate A R) (t : ThomHomologySpec.Tables A)
    (hr : reducedTables p A R c t) (d : ThomHomologySpec.StructureMaps A)
    (hd : RankOneSpec.Stage A R d) :
    ∃ ι : Chart p A, stable c t d ι := by
  obtain ⟨e,g,h,ι,hι⟩ := poly p A R c t hr d hd
  exact ⟨ι,e,g,h,hι⟩

open MilnorGradedModelSpec
lemma includeP_gen (p j : ℕ) : includeP p (polyGen p j) = pExp p j := by
  by_cases h : j = 0
  · simp [includeP,polyGen,h,MilnorGradedModelSpec.one,pExp]
  simp [includeP,polyGen,h]

lemma split_stage {A : Utower} {R : ThomRingSpec.Ring A}
    {c : RankOneSpec.Coordinate A R} {t : ThomHomologySpec.Tables A}
    {d : ThomHomologySpec.StructureMaps A} {ι : Chart p A}
    (h : stable c t d ι) (N : Model p) (L : Comodule N.toCoalgebra Exp)
    (r k : ℕ) (hr : 0 < r) :
    ∃ fp : BP p A r k →ₗ[ℤ] BP p A (r+1) k, ∀ y,
      rho L (ι (r+1) k (Nat.succ_pos r) (fp y)).val = rho L (ι r k hr y).val := by
  obtain ⟨e,g,_,_,_,htr,_⟩ := h
  obtain ⟨_,fp,_,_,hf⟩ := htr r k hr
  exact ⟨fp,fun y => by rw [hf]⟩

open MilnorGradedModel.Linear
variable {N : Model p} {L : Comodule N.toCoalgebra Exp}

lemma tensor_bil (N : Model p) (x y : Tensor p (B p) Exp) :
    tensorMul N x y = bil (fun i j => ten (N.mul i.1 j.1) (b p (i.2 + j.2))) x y := rfl

lemma coact_mul (h : regular N L) (f g : Poly p) :
    MilnorGradedModelSpec.ext L.coact (f*g).coeff =
    tensorMul N (MilnorGradedModelSpec.ext L.coact f.coeff)
      (MilnorGradedModelSpec.ext L.coact g.coeff) := by
  have mono' (i : Exp) (s : ZMod p) :
      MilnorGradedModelSpec.ext L.coact (monomial i s).coeff = s • L.coact i := by
    change Finsupp.linearCombination _ _ (Finsupp.single i s) = _
    rw [Finsupp.linearCombination_single]
  induction f using MvPolynomial.induction_on' with
  | add x y hx hy =>
    rw [add_mul,AddMonoidAlgebra.coeff_add,ext_add,hx,hy,AddMonoidAlgebra.coeff_add,ext_add]
    simp only [tensor_bil,bil_addL]
  | monomial i s =>
    induction g using MvPolynomial.induction_on' with
    | add x y hx hy =>
      rw [mul_add,AddMonoidAlgebra.coeff_add,ext_add,hx,hy,AddMonoidAlgebra.coeff_add,ext_add]
      simp only [tensor_bil,bil_addR]
    | monomial j t =>
      rw [monomial_mul_monomial,mono',mono',mono',h.2.2.1]
      simp only [tensor_bil,bil_smulL,bil_smulR,mul_smul]
      exact smul_comm _ _ _

lemma rho_mul (h : regular N L) (f g : Poly p) :
    rho L (f*g) = tensorMul N (rho L f) (rho L g) := by
  unfold rho
  rw [map_mul,coact_mul h]

lemma rho_one (h : regular N L) : rho L 1 = b p (one p,0) := by
  unfold rho
  rw [map_one]
  change MilnorGradedModelSpec.ext L.coact (b p 0) = _
  rw [ext_b,h.2.1]

lemma block_coaction {A : Utower} {R : ThomRingSpec.Ring A}
    {c : RankOneSpec.Coordinate A R} {t : ThomHomologySpec.Tables A}
    {d : ThomHomologySpec.StructureMaps A} {ι : Chart p A}
    (h : stable c t d ι) (hl : regular N L)
    (r s k l : ℕ) (hr : 0 < r) (hs : 0 < s)
    (a : ThomHomologySpec.Mono r k) (v : ThomHomologySpec.Mono s l) :
    ∃ z : ThomHomologySpec.B A (r+s) (k+l),
      ThomHomologySpec.Product A R r s k l (t r k hr a) (t s l hs v) z ∧
      rho L (ι (r+s) (k+l) (Nat.add_pos_left hr s) (red p A (r+s) (k+l) z)).val =
        tensorMul N (rho L (ι r k hr (red p A r k (t r k hr a))).val)
          (rho L (ι s l hs (red p A s l (t s l hs v))).val) := by
  obtain ⟨_,_,_,_,_,_,hm⟩ := h
  obtain ⟨z,hz,he⟩ := hm r s k l hr hs a v
  exact ⟨z,hz,by rw [he,rho_mul hl]⟩

lemma unit_coaction {A : Utower} {R : ThomRingSpec.Ring A}
    {c : RankOneSpec.Coordinate A R} {t : ThomHomologySpec.Tables A}
    {d : ThomHomologySpec.StructureMaps A} {ι : Chart p A}
    (h : stable c t d ι) (hl : regular N L) :
    ∃ a : ThomHomologySpec.Mono 1 0, a.val = 0 ∧
      rho L (ι 1 0 (by decide) (red p A 1 0 (t 1 0 (by decide) a))).val = b p (one p,0) := by
  obtain ⟨_,_,⟨_,_,_,a,ha,_⟩,hm,_⟩ := h
  refine ⟨a,ha,?_⟩
  rw [hm,ha,monomial_zero',map_one,rho_one hl]

lemma includeP_zero {x : B p} (hx : P x) : includeP p x = 0 ↔ x = one p := by
  constructor
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · change x.val.1 = 0
      ext i
      by_cases hi : i = 0
      · subst i; exact x.property.1
      by_contra hn
      have hm : i ∈ x.val.1.support := Finsupp.mem_support_iff.mpr hn
      have e := DFunLike.congr_fun h (p^i-2)
      rw [includeP,Finsupp.sum_apply,Finsupp.sum] at e
      have hz := (Finset.sum_eq_zero_iff.mp e) i hm
      simp [pExp,hi,variableExp] at hz
      exact hn hz
    · exact hx
  · rintro rfl; simp [includeP,one]

lemma rho_split_mono (e : Poly p ≃ₐ[ZMod p] Poly p) (he : e.toAlgHom = splitHom p)
    (L : Comodule N.toCoalgebra Exp) (i : Exp) :
    rho L (e.symm (mono p i)) = L.coact i := by
  rw [rho,← he,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply]
  exact ext_b L.coact i

lemma thom_inclusion (h : regular N L) (e : Poly p ≃ₐ[ZMod p] Poly p)
    (he : e.toAlgHom = splitHom p) (x : B p) (hx : P x) :
    thom L (e.symm (mono p (includeP p x))) = b p x := by
  rw [thom,rho_split_mono e he,h.2.2.2.2.1 x hx,← MilnorGradedModel.ext_comp]
  refine Eq.trans ?_ (N.right x)
  simp only [ext_b]
  simp only [MilnorGradedModelSpec.ext,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' := Finsupp.mem_support_iff.mp hz
  have right : P z.2 := by
    have eq := DFunLike.congr_fun (N.poly_sub x hx) z
    by_contra hn
    simp [project₂,hn] at eq
    exact hz' eq.symm
  by_cases hy : z.2 = one p
  · simp [b,N.aug,hy,includeP,one]
  · simp [b,N.aug,includeP_zero right,hy]

lemma thom_complement (h : regular N L) (e : Poly p ≃ₐ[ZMod p] Poly p)
    (he : e.toAlgHom = splitHom p) (i : ℕ) (hi : ¬ special p i) :
    thom L (e.symm (mono p (variableExp i))) = 0 := by
  rw [thom,rho_split_mono e he,h.2.2.2.1 i hi,ext_b]
  simp [variableExp]

theorem ingredients (hm : modThom) (sp : splitting) (gr : graded)
    (re : residues) (co : coinvariants) :
    ProductTheorems.reducedKunneth.{0,0} ∧ ThomStableCoactionSpec.coordinates ∧ modThom ∧
    ThomWordActionSpec.matrix ∧ MilnorGradedModelSpec.realization :=
  ⟨OrdinaryProducts.reducedKunneth,coordinates sp gr re co,hm,
    ThomWordAction.matrix,MilnorGradedModel.realization⟩


abbrev Factors (p : ℕ) :=
  {x : B p // P x} × {m : Exp // ∀ i, special p i → m i = 0}

def joinFactors (u : Factors p) : Exp := includeP p u.1.val + u.2.val

lemma power_ge (hp : p.Prime) {j : ℕ} (hj : j ≠ 0) : 2 ≤ p^j :=
  hp.two_le.trans (Nat.le_self_pow hj _)

lemma special_power (hp : p.Prime) {j : ℕ} (hj : j ≠ 0) : special p (p^j-2) := by
  cases j with
  | zero => contradiction
  | succ j => exact ⟨j,Nat.sub_add_cancel (power_ge hp hj)⟩

lemma readP (hp : p.Prime) (x : B p) {j : ℕ} (hj : j ≠ 0) :
    includeP p x (p^j-2) = x.val.1 j := by
  rw [includeP,Finsupp.sum_apply,Finsupp.sum_eq_single j]
  · simp [pExp,hj,variableExp]
  · intro i hi hij
    have hi' : i ≠ 0 := by rintro rfl; exact hi x.property.1
    have h : p^i-2 ≠ p^j-2 := by
      intro e
      have := power_ge hp hi'
      have := power_ge hp hj
      exact hij ((pow_right_strictMono₀ hp.one_lt).injective (by omega))
    simp [pExp,hi',variableExp,Ne.symm h]
  · simp

lemma factors_injective (hp : p.Prime) : Function.Injective (joinFactors (p := p)) := by
  rintro ⟨⟨x,hx⟩,⟨m,hm⟩⟩ ⟨⟨y,hy⟩,⟨n,hn⟩⟩ e
  change includeP p x + m = includeP p y + n at e
  have h : x = y := by
    apply Subtype.ext
    refine Prod.ext ?_ (hx.trans hy.symm)
    ext i
    by_cases hi : i = 0
    · subst i; exact x.property.1.trans y.property.1.symm
    have v := DFunLike.congr_fun e (p^i-2)
    simpa only [Finsupp.add_apply,readP hp _ hi,hm _ (special_power hp hi),
      hn _ (special_power hp hi),add_zero] using v
  subst y
  obtain rfl := add_left_cancel e
  rfl

def polyIndex (p : ℕ) (a : Exp) (h : a 0 = 0) : B p := ⟨(a,0),h,by simp⟩

lemma factors_surjective (p : ℕ) : Function.Surjective (joinFactors (p := p)) := by
  intro m
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨(⟨one p,rfl⟩,⟨0,by simp⟩),by simp [joinFactors,includeP,one]⟩
  | add m n hm hn =>
    obtain ⟨⟨⟨x,_⟩,⟨a,ha⟩⟩,rfl⟩ := hm
    obtain ⟨⟨⟨y,_⟩,⟨c,hc⟩⟩,rfl⟩ := hn
    let z := polyIndex p (x.val.1+y.val.1) (by simp [x.property.1,y.property.1])
    refine ⟨(⟨z,rfl⟩,⟨a+c,fun i hi => by simp [ha i hi,hc i hi]⟩),?_⟩
    have h : includeP p z = includeP p x + includeP p y :=
      Finsupp.sum_add_index' (h := fun j n => n • pExp p j)
        (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    simp only [joinFactors,h]
    ac_rfl
  | single i n =>
    by_cases hi : special p i
    · obtain ⟨j,hj⟩ := hi
      let z := polyIndex p (Finsupp.single (j+1) n) (by simp)
      refine ⟨(⟨z,rfl⟩,⟨0,by simp⟩),?_⟩
      have h : p^(j+1)-2 = i := by omega
      simp [joinFactors,includeP,z,polyIndex,Finsupp.sum_single_index,pExp,h,variableExp]
    · refine ⟨(⟨one p,rfl⟩,⟨Finsupp.single i n,?_⟩),by simp [joinFactors,includeP,one]⟩
      intro j hj
      exact Finsupp.single_eq_of_ne (show j ≠ i by rintro rfl; contradiction)

def factorEquiv (hp : p.Prime) : Factors p ≃ Exp :=
  Equiv.ofBijective joinFactors ⟨factors_injective hp,factors_surjective p⟩


lemma degreeP (hp : p.Prime) (x : B p) (hx : P x) :
    2 * ThomHomologySpec.weight (includeP p x) = deg x := by
  unfold deg includeP
  rw [show x.val.2 = 0 from hx]
  simp only [degreeSum,map_zero,Multiset.map_zero,Multiset.sum_zero,add_zero]
  generalize x.val.1 = a
  induction a using Finsupp.induction_linear with
  | zero => simp [ThomHomologySpec.weight]
  | add a c ha hc =>
    rw [Finsupp.sum_add_index' (h := fun j n => n • pExp p j) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _),
      ThomHomology.add_weight,mul_add,ha,hc,map_add,Multiset.map_add,Multiset.sum_add]
  | single i n =>
    rw [Finsupp.sum_single_index (by simp),Finsupp.toMultiset_single,
      ← Multiset.coe_mapAddMonoidHom,map_nsmul,Multiset.coe_mapAddMonoidHom,
      Multiset.map_singleton,Multiset.sum_nsmul,Multiset.sum_singleton]
    by_cases hi : i = 0
    · simp [hi,pExp,ThomHomologySpec.weight]
    have he : p^i-2+1 = p^i-1 := by have := power_ge hp hi; omega
    simp [pExp,hi,variableExp,ThomHomologySpec.weight,he]
    ring

open MilnorGradedModel (SupportedOn ext_comp ten_basis)
open MilnorGradedModelSpec (ext)

lemma poly_support (N : Model p) (x : B p) (hx : P x) (z : B p × B p)
    (hz : z ∈ (N.comul x).support) : P z.1 ∧ P z.2 := by
  by_contra hn
  have eq := DFunLike.congr_fun (N.poly_sub x hx) z
  simp [project₂,show ¬ (P z.1 ∧ P z.2) from hn] at eq
  exact Finsupp.mem_support_iff.mp hz eq.symm

def shiftRight (p : ℕ) (m : Exp) (z : B p × B p) :=
  b p (z.1, includeP p z.2 + m)

def delta (hp : p.Prime) (N : Model p) (i : Exp) :=
  let u := (factorEquiv hp).symm i
  MilnorGradedModelSpec.ext (shiftRight p u.2.val) (N.comul u.1.val)

lemma delta_eq (hp : p.Prime) (N : Model p) (x : B p) (hx : P x) (m : Exp)
    (hm : ∀ i, special p i → m i = 0) :
    delta hp N (includeP p x + m) =
      MilnorGradedModelSpec.ext (shiftRight p m) (N.comul x) := by
  let u : Factors p := (⟨x,hx⟩,⟨m,hm⟩)
  change delta hp N (factorEquiv hp u) = _
  simp only [delta,Equiv.symm_apply_apply,u]

lemma ext_agree {I J : Type} {f g : I → Vec p J} {v : Vec p I}
    (h : ∀ i ∈ v.support, f i = g i) :
    MilnorGradedModelSpec.ext f v = MilnorGradedModelSpec.ext g v := by
  simp only [MilnorGradedModelSpec.ext,Finsupp.linearCombination_apply,Finsupp.sum]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

def splitComodule (hp : p.Prime) (N : Model p) : Comodule N.toCoalgebra Exp where
  deg i := 2 * ThomHomologySpec.weight i
  coact := delta hp N
  graded := by
    intro i
    obtain ⟨⟨⟨x,hx⟩,⟨m,hm⟩⟩,rfl⟩ := factors_surjective p i
    change MilnorGradedModelSpec.homogeneous _ _ (delta hp N (includeP p x + m))
    rw [delta_eq hp N x hx m hm]
    apply SupportedOn.extend
    intro z hz
    apply SupportedOn.basis
    have ht := N.graded x z hz
    simp only [N.degree] at ht
    simp only [joinFactors,N.degree,ThomHomology.add_weight,mul_add,
      degreeP hp x hx,degreeP hp z.2 (poly_support N x hx z hz).2]
    omega
  counit := by
    intro i
    obtain ⟨⟨⟨x,hx⟩,⟨m,hm⟩⟩,rfl⟩ := factors_surjective p i
    simp only [joinFactors,delta_eq hp N x hx m hm,← ext_comp,shiftRight,ext_b]
    have t := congrArg (MilnorGradedModelSpec.ext (fun y => b p (includeP p y + m))) (N.left x)
    simpa only [← ext_comp,ext_smul,ext_b] using t
  assoc := by
    intro i
    obtain ⟨⟨⟨x,hx⟩,⟨m,hm⟩⟩,rfl⟩ := factors_surjective p i
    let f := fun z : B p × B p × B p => b p (z.1,z.2.1,includeP p z.2.2 + m)
    have t := congrArg (MilnorGradedModelSpec.ext f) (N.assoc x)
    simp only [joinFactors,delta_eq hp N x hx m hm,← ext_comp,shiftRight,ext_b]
    simp only [← ext_comp,ext_b,ten,f] at t
    refine t.trans ?_
    apply ext_agree
    intro z hz
    rw [delta_eq hp N z.2 (poly_support N x hx z hz).2 m hm]
    simp only [ten,ext_b,← ext_comp,shiftRight]

def plusP (x y : B p) := polyIndex p (x.val.1+y.val.1) (by simp [x.property.1,y.property.1])

lemma plusP_mul (N : Model p) (x y : B p) (hx : P x) (hy : P y) :
    N.mul x y = b p (plusP x y) :=
  N.polynomial x y hx hy _ (by simp [plusP,polyIndex,show y.val.2 = 0 from hy])

lemma plusP_inc (x y : B p) : includeP p (plusP x y) = includeP p x + includeP p y :=
  Finsupp.sum_add_index' (h := fun j n => n • pExp p j)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

lemma delta_add (hp : p.Prime) (N : Model p) (i j : Exp) :
    delta hp N (i+j) = tensorMul N (delta hp N i) (delta hp N j) := by
  obtain ⟨⟨⟨x,hx⟩,⟨m,hm⟩⟩,rfl⟩ := factors_surjective p i
  obtain ⟨⟨⟨y,hy⟩,⟨n,hn⟩⟩,rfl⟩ := factors_surjective p j
  simp only [joinFactors,delta_eq hp N x hx m hm,delta_eq hp N y hy n hn]
  rw [add_add_add_comm,← plusP_inc,delta_eq hp N _ (show P (plusP x y) from rfl) _
    (fun i hi => by simp [hm i hi,hn i hi])]
  have ht := N.compat x y
  rw [plusP_mul N x y hx hy,ext_b] at ht
  rw [ht]
  simp only [ttimes,tensorMul,← ext_comp,shiftRight,ext_b,ext_smul]
  apply ext_agree
  intro a ha
  apply ext_agree
  intro c hc
  obtain ⟨h₁,h₂⟩ := poly_support N x hx a ha
  obtain ⟨h₃,h₄⟩ := poly_support N y hy c hc
  have hs : sign p (deg a.2) (deg c.1) = 1 := by
    rw [sign,← degreeP hp a.2 h₂,mul_assoc,pow_mul]
    simp
  rw [hs,one_smul,plusP_mul N a.1 c.1 h₁ h₃,plusP_mul N a.2 c.2 h₂ h₄,
    ten_basis,ext_b,shiftRight,plusP_inc,ten_basis,add_add_add_comm]

theorem regular_split (hp : p.Prime) (N : Model p) : regular N (splitComodule hp N) := by
  have unit (m : Exp) (hm : ∀ i, special p i → m i = 0) :
      delta hp N m = b p (one p,m) := by
    have t := delta_eq hp N (one p) rfl m hm
    rw [N.unital,ext_b] at t
    simpa [includeP,one,shiftRight] using t
  refine ⟨fun _ => rfl,unit 0 (by simp),delta_add hp N,?_,?_,includeP_gen p,?_⟩
  · intro i hi
    apply unit
    intro j hj
    exact Finsupp.single_eq_of_ne (show j ≠ i by rintro rfl; contradiction)
  · intro x hx
    have t := delta_eq hp N x hx 0 (by simp)
    unfold shiftRight at t
    simp only [add_zero] at t
    exact t
  · intro i
    obtain ⟨⟨⟨x,hx⟩,⟨m,hm⟩⟩,rfl⟩ := factors_surjective p i
    change SupportedOn (fun z => P z.1) (delta hp N (includeP p x + m))
    rw [delta_eq hp N x hx m hm]
    exact SupportedOn.extend fun a ha => SupportedOn.basis (poly_support N x hx a ha).1

section Points
variable {K : Type} [CommRing K] [Algebra (ZMod p) K]

def point (p : ℕ) [Algebra (ZMod p) K] (a d : ℕ → K) :
    Tensor p (B p) Exp →ₗ[ZMod p] K :=
  Finsupp.linearCombination (ZMod p) fun z =>
    aeval d (mono p (includeP p z.1)) * aeval a (mono p z.2)

lemma point_b (a d : ℕ → K) (x : B p) (i : Exp) :
    point p a d (b p (x,i)) = aeval d (mono p (includeP p x)) * aeval a (mono p i) := by
  simp [point,b]

lemma mono_add (p : ℕ) (i j : Exp) : mono p (i+j) = mono p i * mono p j := by
  simp [mono,monomial_mul_monomial]

lemma mono_zero (p : ℕ) : mono p 0 = 1 := rfl

lemma point_mul (a d : ℕ → K) (N : Model p) (x y : Tensor p (B p) Exp)
    (hx : ∀ z ∈ x.support, P z.1) (hy : ∀ z ∈ y.support, P z.1) :
    point p a d (tensorMul N x y) = point p a d x * point p a d y := by
  rw [tensor_bil]
  refine vector_induction x (by simp [bil_zeroL])
    (by intro i j hi hj; rw [bil_addL,map_add,hi,hj,map_add,add_mul])
    (by intro s i hi; rw [bil_smulL,map_smul,hi,map_smul,smul_mul_assoc]) ?_
  intro i hi
  refine vector_induction y (by simp [bil_zeroR])
    (by intro i j hi hj; rw [bil_addR,map_add,hi,hj,map_add,mul_add])
    (by intro s i hi; rw [bil_smulR,map_smul,hi,map_smul,mul_smul_comm]) ?_
  intro j hj
  rw [bil_b,plusP_mul N _ _ (hx i hi) (hy j hj),ten_basis]
  obtain ⟨i,m⟩ := i
  obtain ⟨j,n⟩ := j
  simp only [point_b,plusP_inc,mono_add,map_mul]
  ring

lemma mono_coord (hp : p.Prime) (a : ℕ → K) (j : ℕ) :
    aeval a (mono p (pExp p j)) = coord p a j := by
  by_cases hj : j = 0
  · simp [hj,pExp,mono_zero,coord,strict,unitSeries]
    rw [show (1 : ℕ) = 0+1 from rfl, PowerSeries.coeff_succ_mul_X]; simp
  rw [pExp,ite_eq_right hj]
  change aeval a (X (p^j-2) : Poly p) = _
  rw [aeval_X,coord]
  have h := power_ge hp hj
  conv_rhs => rw [show p^j = p^j-2+1+1 by omega]
  simp [strict,unitSeries]

lemma powerP (N : Model p) (j n : ℕ) :
    ∃ x : B p, P x ∧ MilnorGradedModelSpec.pow N.mul (polyGen p j) n = b p x ∧
      mono p (includeP p x) = mono p (pExp p j) ^ n := by
  induction n with
  | zero =>
    refine ⟨one p,rfl,rfl,?_⟩
    simp [includeP,one,mono_zero]
  | succ n ih =>
    obtain ⟨x,hx,he,hm⟩ := ih
    have hj : P (polyGen p j) := by unfold polyGen; split <;> rfl
    refine ⟨plusP x (polyGen p j),rfl,?_,?_⟩
    · rw [MilnorGradedModelSpec.pow,he,times,ext_b,ext_b,plusP_mul N x _ hx hj]
    rw [plusP_inc,mono_add,hm,includeP_gen,pow_succ]

lemma point_special (hp : p.Prime) (gen : GeneratorLaws N) (h : regular N L)
    (a d : ℕ → K) (j : ℕ) :
    point p a d (L.coact (pExp p j)) =
      ∑ i ∈ Finset.range (j+1), coord p d (j-i)^(p^i) * coord p a i := by
  have hj : P (polyGen p j) := by unfold polyGen; split <;> rfl
  rw [← includeP_gen p j,h.2.2.2.2.1 _ hj,gen.2.2.1,MilnorGradedModel.ext_sum,map_sum,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨x,_,hx,hm⟩ := powerP N (j-i.val) (p^i.val)
  rw [hx,ten_basis,ext_b,point_b,hm,includeP_gen,map_pow,mono_coord hp,mono_coord hp]

lemma point_generator (hp : p.Prime) (gen : GeneratorLaws N) (h : regular N L)
    (eqv : equivariance) (a d : ℕ → K) (hd : additive p d) (i : ℕ) :
    point p a d (L.coact (variableExp i)) = action p a d i := by
  rcases subsingleton_or_nontrivial K with H | H
  · exact Subsingleton.elim _ _
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) K) p hp.ne_zero
  obtain ⟨_,hc,hs⟩ := eqv p hp K a d hd
  by_cases hi : special p i
  · obtain ⟨j,hj⟩ := hi
    have he : pExp p (j+1) = variableExp i := by simp [pExp,← hj]
    rw [← he,point_special hp gen h,← hs,← mono_coord hp,he]
    exact aeval_X _ _
  rw [h.2.2.2.1 i hi,point_b,hc i hi]
  simp only [includeP,one,Finsupp.sum_zero_index,mono_zero,map_one,one_mul]
  exact aeval_X _ _

lemma coact_support (h : regular N L) (v : Vec p Exp) :
    ∀ z ∈ (MilnorGradedModelSpec.ext L.coact v).support, P z.1 :=
  SupportedOn.extend (x := v) (f := L.coact) (q := fun z : B p × Exp => P z.1) fun i _ => h.2.2.2.2.2.2 i

lemma point_polynomial (hp : p.Prime) (gen : GeneratorLaws N) (h : regular N L)
    (eqv : equivariance) (a d : ℕ → K) (hd : additive p d) (f : Poly p) :
    point p a d (MilnorGradedModelSpec.ext L.coact f.coeff) =
      aeval (action p a d) f := by
  induction f using MvPolynomial.induction_on with
  | C s =>
    change point p a d (Finsupp.linearCombination _ L.coact (Finsupp.single 0 s)) = _
    rw [Finsupp.linearCombination_single,map_smul,h.2.1,point_b,aeval_C]
    simp [includeP,one,mono_zero,Algebra.smul_def]
  | add f g hf hg =>
    rw [AddMonoidAlgebra.coeff_add,ext_add,map_add,hf,hg,map_add]
  | mul_X f i hf =>
    rw [coact_mul h,point_mul a d N _ _ (coact_support h _) (coact_support h _),
      hf,map_mul,aeval_X]
    change _ * point p a d (MilnorGradedModelSpec.ext L.coact (b p (variableExp i))) = _
    rw [ext_b,point_generator hp gen h eqv a d hd]

theorem series (hp : p.Prime) (gen : GeneratorLaws N) (h : regular N L)
    (eqv : equivariance) (a d : ℕ → K) (hd : additive p d) (f : Poly p) :
    point p a d (rho L f) = aeval (compose (splitMap p a) d) f := by
  rcases subsingleton_or_nontrivial K with H | H
  · exact Subsingleton.elim _ _
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) K) p hp.ne_zero
  rw [rho,point_polynomial hp gen h eqv a d hd,evalSplit,(eqv p hp K a d hd).1]

end Points

def universalD (p : ℕ) : ℕ → Poly p := part (special p) X

lemma projectP (p : ℕ) (i : ℕ) (hi : special p i) : universalD p i = X i := by
  simp [universalD,part,hi]

lemma eval_include (hp : p.Prime) (x : B p) :
    aeval (universalD p) (mono p (includeP p x)) = mono p (includeP p x) := by
  conv_rhs => rw [← aeval_X_left_apply (mono p (includeP p x))]
  simp only [mono,aeval_monomial,Finsupp.prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hs : special p i := by
    by_contra hn
    apply Finsupp.mem_support_iff.mp hi
    rw [includeP,Finsupp.sum_apply,Finsupp.sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 0
    · simp [pExp,hj]
    have hne : i ≠ p^j-2 := by rintro rfl; exact hn (special_power hp hj)
    simp [pExp,hj,variableExp,hne]
  rw [projectP p i hs]

def decode (hp : p.Prime) (f : Poly p) : Vec p (B p) :=
  MilnorGradedModelSpec.ext (fun i => b p ((factorEquiv hp).symm i).1.val) f.coeff

lemma decode_mono (hp : p.Prime) (x : B p) (hx : P x) :
    decode hp (mono p (includeP p x)) = b p x := by
  let u : Factors p := (⟨x,hx⟩,⟨0,by simp⟩)
  have e : factorEquiv hp u = includeP p x := add_zero _
  rw [← e]
  unfold decode
  change MilnorGradedModelSpec.ext _ (b p (factorEquiv hp u)) = _
  rw [ext_b,Equiv.symm_apply_apply]

lemma decode_point (hp : p.Prime) (v : Tensor p (B p) Exp)
    (hv : ∀ z ∈ v.support, P z.1) :
    decode hp (point p 0 (universalD p) v) =
    MilnorGradedModelSpec.ext (fun z => if z.2 = 0 then b p z.1 else 0) v := by
  refine vector_induction v (by simp [decode,ext_zero]) ?_ ?_ ?_
  · intro i j hi hj
    unfold decode at *
    rw [map_add,AddMonoidAlgebra.coeff_add,ext_add,hi,hj,ext_add]
  · intro s i hi
    unfold decode at *
    rw [map_smul,AddMonoidAlgebra.coeff_smul,ext_smul,hi,ext_smul]
  · rintro ⟨x,i⟩ hi
    rw [point_b,eval_include hp,ext_b]
    by_cases he : i = 0
    · subst i
      simpa only [mono_zero,map_one,mul_one,ite_true] using decode_mono hp x (hv _ hi)
    have hz : aeval (0 : ℕ → Poly p) (mono p i) = 0 := by
      rw [MvPolynomial.aeval_zero,mono,constantCoeff_monomial,ite_eq_right he,map_zero]
    rw [hz,mul_zero]; simp [he,decode,ext_zero]

open PowerSeries in
lemma compose_empty {K : Type} [CommRing K] (d : ℕ → K) : compose 0 d = d := by
  have h : unitSeries (0 : ℕ → K) = 1 := by
    ext i
    cases i <;> simp [unitSeries]
  have hd : HasSubst (strict d) :=
    .of_constantCoeff_zero (show constantCoeff (strict d) = 0 by simp [strict])
  funext i
  have hs : strict (0 : ℕ → K) = PowerSeries.X := by rw [strict,h,one_mul]
  rw [compose,hs,subst_X hd]
  simp [strict,unitSeries]

lemma thom_formula (hp : p.Prime) (gen : GeneratorLaws N) (h : regular N L)
    (eqv : equivariance) (f : Poly p) :
    thom L f = decode hp (aeval (universalD p) f) := by
  have hd : additive p (universalD p) := by intro i hi; simp [universalD,part,hi]
  have hz : splitMap p (0 : ℕ → Poly p) = 0 := by
    have e (q : ℕ → Prop) : part q (0 : ℕ → Poly p) = 0 := by funext i; simp [part]
    rw [splitMap,e,e,compose_empty]
  have t := series hp gen h eqv 0 _ hd f
  rw [hz,compose_empty] at t
  rw [← t,rho,decode_point hp _ (coact_support h _)]
  rfl
theorem universal_formula (hp : p.Prime) (gen : GeneratorLaws N)
    (h : regular N L) (eqv : equivariance) : formula L := by
  refine ⟨?_,?_,?_,?_⟩
  · intro K _ _ a d hd f
    rw [← series hp gen h eqv a d hd]
    simp only [point,Finsupp.linearCombination_apply,Algebra.smul_def,mul_assoc]
  · intro j
    have hj : P (polyGen p j) := by unfold polyGen; split <;> rfl
    rw [thom_formula hp gen h eqv,← includeP_gen p j,eval_include hp,decode_mono hp _ hj]
  · intro i hi
    rw [thom_formula hp gen h eqv,aeval_X]
    simp [universalD,part,hi,decode,ext_zero]
  · intro f
    let π : Poly p →ₐ[ZMod p] Poly p := aeval (universalD p)
    have e : π.comp π = π := by
      apply algHom_ext
      intro i
      by_cases hi : special p i <;> simp [π,universalD,part,hi]
    rw [thom_formula hp gen h eqv,thom_formula hp gen h eqv]
    exact congrArg (decode hp) (DFunLike.congr_fun e f).symm

open ThomWordActionSpec UniversalHomologySpec OddPowerSpec SmashSpec ProductSpec
open P202Specs.RelativeSingularChains

def wordEvaluation (L : Comodule N.toCoalgebra Exp)
    (test : B p → MilnorConvolutionSpec.Fn p) (w : List ℕ) : Poly p →+ Poly p where
  toFun f := Finsupp.linearCombination (ZMod p)
    (fun z : B p × Exp => monomial z.2 (test z.1 w)) (rho L f)
  map_zero' := by simp [rho,ext_zero]
  map_add' f g := by simp only [rho,map_add,AddMonoidAlgebra.coeff_add,ext_add]

lemma evaluate_eq (L : Comodule N.toCoalgebra Exp)
    (test : B p → MilnorConvolutionSpec.Fn p) (w : List ℕ) (f : Poly p) :
    evaluate L test w f = wordEvaluation L test w f := by
  simp only [evaluate,wordEvaluation,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Finsupp.linearCombination_apply,smul_monomial,smul_eq_mul]

lemma int_span {M : Type} [AddCommGroup M] [Module ℤ M] {S : Set M}
    {q : M → Prop} (base : ∀ x ∈ S, q x) (zero : q 0)
    (add : ∀ x y, q x → q y → q (x+y)) (neg : ∀ x, q x → q (-x))
    {x : M} (hx : x ∈ Submodule.span ℤ S) : q x := by
  induction hx using Submodule.span_induction with
  | mem x h => exact base x h
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul s x _ h =>
    induction s using Int.induction_on with
    | zero => rw [← sub_self (1 : ℤ),sub_smul,sub_self]; exact zero
    | succ n ih => rw [add_smul,one_smul]; exact add _ _ ih h
    | pred n ih => rw [sub_smul,one_smul,sub_eq_add_neg]; exact add _ _ ih (neg _ h)

lemma detects_of_basis {A : Utower} {R : ThomRingSpec.Ring A}
    {c : RankOneSpec.Coordinate A R} {t : ThomHomologySpec.Tables A}
    {d : ThomHomologySpec.StructureMaps A} {ι : Chart p A}
    (hs : stable c t d ι)
    (test : B p → MilnorConvolutionSpec.Fn p) (a : ∀ X : Pair.{0}, Letters p X)
    (hb : ∀ r k l hr (w : List ℕ), (p = 2 → 0 ∉ w) →
      ∀ h : degree p (ThomHomologySpec.deg r l) w = ThomHomologySpec.deg r k,
      ∀ i : ThomHomologySpec.Mono r k,
        ∃ y : ThomHomologySpec.B A r l,
          evaluate L test w (mono p i.val) =
            splitHom p (ι r l hr (red p A r l y)).val ∧
          ∀ u : Coh p (pt (A.level r)) (ThomHomologySpec.deg r l),
            lineEval (regrade h (run (a (pt (A.level r))) u w)) (t r k hr i) =
              lineEval u y) :
    detects L test a ι := by
  obtain ⟨_,_,_,ht,_⟩ := hs
  intro r k l hr w hw h x
  have hx : x ∈ Submodule.span ℤ (Set.range (t r k hr)) := by rw [Module.Basis.span_eq]; trivial
  refine int_span (q := fun x => ∃ y : ThomHomologySpec.B A r l,
    evaluate L test w (ι r k hr (red p A r k x)).val =
      splitHom p (ι r l hr (red p A r l y)).val ∧
    ∀ u : Coh p (pt (A.level r)) (ThomHomologySpec.deg r l),
      lineEval (regrade h (run (a (pt (A.level r))) u w)) x = lineEval u y) ?_ ?_ ?_ ?_ hx
  · intro x hx
    obtain ⟨i,rfl⟩ := hx
    rw [ht]
    exact hb r k l hr w hw h i
  ·
    refine ⟨0,?_,?_⟩
    · simp only [evaluate_eq,map_zero,Submodule.coe_zero]
    intro u
    simp only [lineEval,map_zero]
  · intro x y ih jh
    obtain ⟨u,hu,eu⟩ := ih
    obtain ⟨v,hv,ev⟩ := jh
    refine ⟨u+v,?_,?_⟩
    · simp only [evaluate_eq,map_add,Submodule.coe_add] at hu hv ⊢
      rw [hu,hv]
    intro z
    unfold lineEval at *
    rw [map_add,map_add,eu,ev]
  · intro x ih
    obtain ⟨u,hu,eu⟩ := ih
    refine ⟨-u,?_,?_⟩
    · simp only [evaluate_eq,map_neg,Submodule.coe_neg] at hu ⊢
      rw [hu]
    intro z
    unfold lineEval at *
    simp only [map_neg,eu]

open MilnorConvolutionSpec (Fn convolution splitSum)

/-- Values on the additive generators and the product rule on P. -/
structure PolynomialTest (test : B p → Fn p) : Prop where
  gen : ∀ j, test (polyGen p j) = entry p (p^j)
  mul : ∀ x y, P x → P y → test (plusP x y) = convolution p (test x) (test y)
  supported : ∀ x w, UniversalHomologySpec.weight p w ≠ MilnorGradedModelSpec.deg x → test x w = 0

set_option maxHeartbeats 400000
section Realization
open CategoryTheory MonoidalCategory MilnorSpec MilnorProductSpec
open MilnorExpansionSpec MilnorDetectionSpec EMRepresentSpec
open MilnorGradedModel.Straighten (Tables)

lemma table_unique (e f : Tables p) : e = f := by
  have eq (n : ℕ) (x : SplitIndex p n) : e.e n x = f.e n x := by
    have eq := (e.key n x).trans (f.key n x).symm
    apply Subtype.ext
    apply Prod.ext
    · exact List.Perm.eq_of_pairwise' (e.e n x).property.2.1 (f.e n x).property.2.1
        (Tables.perm_powers (congrArg Prod.fst eq))
    · exact List.Perm.eq_of_pairwise' ((e.e n x).property.2.2.1.imp (fun {_ _} h => h.le))
        ((f.e n x).property.2.2.1.imp (fun {_ _} h => h.le))
        (Tables.perm_powers (congrArg Prod.snd eq))
  cases e
  cases f
  congr 1
  funext n
  exact Equiv.ext (eq n)

lemma generator_lists (e : Tables p) (j : ℕ) :
    (e.lists (polyGen p j)).val =
      (if j = 0 then [] else if p = 2 then [j,j] else [j],[]) := by
  let l := e.lists (polyGen p j)
  have key := e.keys (polyGen p j)
  have fst := congrArg Prod.fst key
  have snd := congrArg Prod.snd key
  apply Prod.ext
  · apply List.Perm.eq_of_pairwise' l.property.2.1
    · split_ifs <;> simp
    apply Tables.perm_powers
    by_cases hj : j = 0
    · simpa [l,hj,MilnorGradedModel.code,encodePowers,polyGen,one,powersOf] using fst
    have h2 : powersOf [j,j] = Finsupp.single j 1 + Finsupp.single j 1 := by
      rw [show [j,j] = [j] ++ [j] by rfl, Tables.powers_append]
      simp [powersOf]
    by_cases hp : p = 2
    · simp only [ite_eq_right hj,ite_eq_left hp,h2]
      simpa [l,hj,hp,MilnorGradedModel.code,encodePowers,polyGen] using fst
    simpa [l,hj,hp,MilnorGradedModel.code,encodePowers,polyGen,powersOf] using fst
  · apply List.Perm.eq_of_pairwise' (l.property.2.2.1.imp (fun {_ _} h => h.le))
    · simp
    apply Tables.perm_powers
    by_cases hj : j = 0 <;> by_cases hp : p = 2 <;> simpa [l,hj,hp,MilnorGradedModel.code,encodePowers,polyGen,one,powersOf] using snd

variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p}
  {u : S 0 ≅ 𝟙_ C} {m : Join S}
  {ξ : ∀ k, HH E S (xiDeg p k)} {τ : ∀ k, HH E S (tauDeg p k)}
  {ex : Expansion ι A} {c : CoordinatesOnWords a}

lemma moveWord (ex : Expansion ι A) (c : CoordinatesOnWords a) {i j : ℕ}
    (h : i = j) (x : HH E S i) :
    wordPair ex c (castGrade S h x) = wordPair ex c x := by subst j; rfl

lemma monPair (hp : p.Prime) (hn : Normal u m ξ τ ex c) (n : ℕ) (l : Index p n)
    (ll : List ℕ) (hl : l.val = (ll,[])) :
    wordPair ex c (mon u m ξ τ n l) =
      wordPair ex c (MilnorSpec.prod E S u m ξ ll) := by
  rw [mon,moveWord,hl]
  have hev : p = 2 ∨ (Even (ll.map (xiDeg p)).sum ∧ Even 0) := by
    by_cases h : p = 2
    · exact .inl h
    refine .inr ⟨?_,Even.zero⟩
    clear hl
    induction ll with
    | nil => exact Even.zero
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons,xiDeg,ite_eq_right h]
      exact (even_two.mul_right _).add ih
  rw [MilnorSpec.prod,hn.2.2.2.1 _ _ _ _ hev,hn.1]
  exact (MilnorConvolution.closure p hp _ _ _ _
    (MilnorProduct.supported ex c (MilnorSpec.prod E S u m ξ ll))
    (MilnorProduct.supported ex c (unit E S u))).2.2

lemma genPair (hp : p.Prime) (hn : Normal u m ξ τ ex c) (e : Tables p) (j : ℕ) :
    wordPair ex c (mon u m ξ τ _ (e.lists (polyGen p j))) = entry p (p^j) := by
  rw [monPair hp hn _ _ _ (generator_lists e j)]
  have h : ∃ i, p^j = p^i := ⟨j,rfl⟩
  rw [entry,dite_eq_left h,← Nat.pow_right_injective hp.one_lt h.choose_spec]
  have un (f : Fn p) (d : ℕ) (hf : MilnorConvolutionSpec.Supported p d f) :=
    (MilnorConvolution.closure p hp _ _ _ _ hf hf).2
  have ht := MilnorProduct.supported ex c (ξ j)
  unfold MilnorProduct.wordPair at ht
  rw [hn.2.1] at ht
  have hu := MilnorProduct.supported ex c (unit E S u)
  unfold MilnorProduct.wordPair at hu
  rw [hn.1] at hu
  by_cases hj : j = 0
  · subst j
    rw [ite_eq_left rfl,MilnorSpec.prod,hn.1,tower]
    by_cases h2 : p = 2 <;> simp [h2,MilnorConvolutionSpec.power,(un _ _ hu).1]
  rw [ite_eq_right hj]
  by_cases h2 : p = 2
  · rw [ite_eq_left h2,ite_eq_left h2,MilnorSpec.prod,MilnorSpec.prod,MilnorSpec.prod,
      hn.2.2.2.1 _ _ _ _ (.inl h2),hn.2.2.2.1 _ _ _ _ (.inl h2),hn.2.1,hn.1]
    simp [MilnorConvolutionSpec.power,(un _ _ ht).1,(un _ _ ht).2]
  rw [ite_eq_right h2,ite_eq_right h2,MilnorSpec.prod,MilnorSpec.prod,
    hn.2.2.2.1 _ _ _ _ (.inr ⟨by simp [xiDeg,h2],Even.zero⟩),hn.2.1,hn.1]
  simp [MilnorConvolutionSpec.power,(un _ _ ht).1,(un _ _ ht).2]

theorem realized_test (hp : p.Prime) (hn : Normal u m ξ τ ex c) (tr : Transport u m ξ τ N)
    (e : Tables p) :
    PolynomialTest (fun x => wordPair ex c (mon u m ξ τ _ (e.lists x))) := by
  refine ⟨genPair hp hn e,?_,?_⟩
  case refine_2 =>
    intro x w hw
    simp [wordPair,hw]
  intro x y hx hy
  obtain ⟨f,hf,_,hm,_⟩ := tr
  have eq := table_unique e ⟨f,hf⟩
  subst e
  have he (x : B p) (hx : P x) : Even (MilnorGradedModelSpec.deg x) := by
    rw [← degreeP hp x hx]
    exact even_two.mul_right _
  have hd : MilnorGradedModelSpec.deg (plusP x y) =
      MilnorGradedModelSpec.deg x + MilnorGradedModelSpec.deg y := by
    rw [← degreeP hp _ (show P (plusP x y) from rfl),plusP_inc,
      ThomHomology.add_weight,mul_add,degreeP hp x hx,degreeP hp y hy]
  have h := hm x y
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  rw [plusP_mul N x y hx hy,b,Finsupp.sum_single_index (by simp),dite_eq_left hd,
    ZMod.val_one,one_smul] at h
  simp only [Tables.lists]
  rw [← hn.2.2.2.1 _ _ _ _ (.inr ⟨he x hx,he y hy⟩),h,moveWord]

end Realization

section Extraction
variable (hp : p.Prime) (test : B p → Fn p)
def firstIndex (hp : p.Prime) (m : Exp) : B p := ((factorEquiv hp).symm m).1.val

lemma first_join (x : B p) (hx : P x) (m : Exp) (hm : ∀ i, special p i → m i = 0) :
    firstIndex hp (includeP p x + m) = x := by
  let u : Factors p := (⟨x,hx⟩,⟨m,hm⟩)
  change firstIndex hp (factorEquiv hp u) = _
  rw [firstIndex,Equiv.symm_apply_apply]

lemma first_inc (x : B p) (hx : P x) : firstIndex hp (includeP p x) = x := by
  simpa using first_join hp x hx 0 (by simp)

lemma first_add (m n : Exp) :
    firstIndex hp (m+n) = plusP (firstIndex hp m) (firstIndex hp n) := by
  obtain ⟨⟨⟨x,hx⟩,⟨i,hi⟩⟩,rfl⟩ := factors_surjective p m
  obtain ⟨⟨⟨y,hy⟩,⟨j,hj⟩⟩,rfl⟩ := factors_surjective p n
  simp only [joinFactors,first_join hp x hx _ hi,first_join hp y hy _ hj]
  rw [add_add_add_comm,← plusP_inc]
  exact first_join hp (plusP x y) rfl _ (fun k hk => by simp [hi k hk,hj k hk])

def testPoly (hp : p.Prime) (test : B p → Fn p) : Poly p →ₗ[ZMod p] Fn p where
  toFun f := Finsupp.linearCombination (ZMod p) (fun i => test (firstIndex hp i)) f.coeff
  map_add' _ _ := by rw [AddMonoidAlgebra.coeff_add,map_add]
  map_smul' _ _ := by rw [AddMonoidAlgebra.coeff_smul,map_smul]; rfl

lemma test_mono (i : Exp) (s : ZMod p) :
    testPoly hp test (monomial i s) = s • test (firstIndex hp i) := by
  change Finsupp.linearCombination _ _ (Finsupp.single i s) = _
  rw [Finsupp.linearCombination_single]

lemma test_mul (ht : PolynomialTest test) (f g : Poly p) :
    testPoly hp test (f*g) = convolution p (testPoly hp test f) (testPoly hp test g) := by
  let : Fact p.Prime := ⟨hp⟩
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [add_mul,map_add,hf,hg,map_add]
    funext w
    simp only [convolution,Pi.add_apply,add_mul,MilnorProduct.splitAdd]
  | monomial i r =>
    induction g using MvPolynomial.induction_on' with
    | add f g hf hg =>
      rw [mul_add,map_add,hf,hg,map_add]
      funext w
      simp only [convolution,Pi.add_apply,mul_add,MilnorProduct.splitAdd]
    | monomial j s =>
      have hx (m : Exp) : P (firstIndex hp m) := ((factorEquiv hp).symm m).1.property
      rw [monomial_mul_monomial,test_mono,test_mono,test_mono,first_add,ht.mul _ _ (hx i) (hx j)]
      funext w
      simp only [convolution,Pi.smul_apply,smul_eq_mul,← MilnorProduct.splitScale]
      apply congrArg (splitSum p w)
      funext u v
      ring


open PowerSeries in
lemma D_entry (ht : PolynomialTest test) (n : ℕ) :
    testPoly hp test (PowerSeries.coeff n (ThomComoduleSpec.strict (universalD p))) = entry p n := by
  by_cases h : ∃ j, n = p^j
  · obtain ⟨j,rfl⟩ := h
    change testPoly hp test (coord p (universalD p) j) = _
    rw [← mono_coord hp,← includeP_gen p j,eval_include hp,mono,test_mono,
      first_inc hp _ (MilnorGradedModel.poly_generator p j),one_smul,ht.gen]
  rw [entry,dite_eq_right h]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff,ThomComoduleSpec.strict]
  | succ n =>
    cases n with
    | zero => exact (h ⟨0,by simp⟩).elim
    | succ i =>
      have hi : ¬special p i := fun ⟨j,hj⟩ => h ⟨j+1,hj⟩
      rw [ThomComoduleSpec.strict,coeff_succ_mul_X]
      simp [unitSeries,universalD,part,hi]

lemma D_power (ht : PolynomialTest test) (k n : ℕ) :
    testPoly hp test (PowerSeries.coeff n (ThomComoduleSpec.strict (universalD p) ^ (k+1))) =
      coefficient p k n := by
  induction k generalizing n with
  | zero => rw [pow_one,coefficient,D_entry hp test ht]
  | succ k ih =>
    rw [pow_succ,PowerSeries.coeff_mul,map_sum,coefficient]
    apply Finset.sum_congr rfl
    intro t _
    rw [test_mul hp test ht,ih,D_entry hp test ht]

abbrev DoublePoly (p : ℕ) := MvPolynomial ℕ (Poly p)
def leftPoly (p : ℕ) : Poly p →ₐ[ZMod p] DoublePoly p :=
  IsScalarTower.toAlgHom (ZMod p) (Poly p) (DoublePoly p)
def rightPoly (p : ℕ) : Poly p →ₐ[ZMod p] DoublePoly p := aeval X

lemma right_coeff (f : Poly p) (i : Exp) :
    (rightPoly p f).coeff i = C (f.coeff i) := by
  have h : rightPoly p = mapAlgHom (Algebra.ofId (ZMod p) (Poly p)) := by
    apply algHom_ext
    intro j
    rw [rightPoly,aeval_X,mapAlgHom_apply,map_X]
  rw [h,mapAlgHom_apply,MvPolynomial.coeff_map]
  rfl

def extract (hp : p.Prime) (test : B p → Fn p) (w : Word) :
    DoublePoly p →ₗ[ZMod p] Poly p where
  toFun f := ⟨Finsupp.mapRange (fun g => testPoly hp test g w)
    (by simp) f.coeff⟩
  map_add' f g := by
    apply MvPolynomial.ext
    intro i
    change testPoly hp test ((f+g).coeff i) w = _
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add,Pi.add_apply]
    rfl
  map_smul' s f := by
    apply MvPolynomial.ext
    intro i
    change testPoly hp test ((s • f).coeff i) w = _
    rw [MvPolynomial.coeff_smul,map_smul,Pi.smul_apply]
    rfl

lemma extract_mul (w : Word) (f g : Poly p) :
    extract hp test w (leftPoly p f * rightPoly p g) =
      testPoly hp test f w • g := by
  apply MvPolynomial.ext
  intro i
  change testPoly hp test ((C f * rightPoly p g).coeff i) w = _
  rw [coeff_C_mul,right_coeff,mul_comm,← smul_eq_C_mul,map_smul,Pi.smul_apply,
    MvPolynomial.coeff_smul,smul_eq_mul,smul_eq_mul,mul_comm]

lemma eval_left (x : ℕ → Poly p) (f : Poly p) :
    aeval (leftPoly p ∘ x) f = leftPoly p (aeval x f) := by
  have h : aeval (leftPoly p ∘ x) = (leftPoly p).comp (aeval x) := by
    apply algHom_ext
    intro i
    simp
  exact DFunLike.congr_fun h f

lemma extract_point (w : Word) (h : regular N L) (f : Poly p) :
    extract hp test w (point p X (leftPoly p ∘ universalD p) (rho L f)) =
      evaluate L test w f := by
  rw [evaluate_eq]
  change _ = Finsupp.linearCombination (ZMod p)
    (fun z : B p × Exp => monomial z.2 (test z.1 w)) (rho L f)
  have hv : ∀ z ∈ (rho L f).support, P z.1 := coact_support h _
  generalize rho L f = v at *
  refine vector_induction v (by simp) (by intros; simp only [map_add, *])
    (by intros; simp only [map_smul, *]) ?_
  rintro ⟨x,i⟩ hi
  rw [point_b,eval_left,eval_include hp]
  change extract hp test w (leftPoly p _ * rightPoly p _) = _
  rw [extract_mul,mono,test_mono,first_inc hp x (hv _ hi),one_smul]
  simp [mono,smul_monomial,b]


def linePoly (p k : ℕ) := mono p (ThomHomology.oneWord k).val

lemma line_zero (p : ℕ) : linePoly p 0 = 1 := rfl
lemma line_succ (p k : ℕ) : linePoly p (k+1) = X k := rfl

open PowerSeries in
lemma line_subst {R : Type} [CommRing R] [Algebra (ZMod p) R]
    (a d : ℕ → R) (k : ℕ) :
    aeval (compose a d) (linePoly p k) =
      ∑ l ∈ Finset.range (k+1), aeval a (linePoly p l) *
        PowerSeries.coeff (k+1) (ThomComoduleSpec.strict d ^ (l+1)) := by
  have hd : HasSubst (ThomComoduleSpec.strict d) :=
    .of_constantCoeff_zero (show PowerSeries.constantCoeff (ThomComoduleSpec.strict d) = 0
      by simp [ThomComoduleSpec.strict])
  have h (i : ℕ) : PowerSeries.coeff (i+1) (ThomComoduleSpec.strict a) =
      aeval a (linePoly p i) := by
    rw [ThomComoduleSpec.strict,coeff_succ_mul_X]
    cases i <;> simp [unitSeries,line_zero,line_succ]
  cases k with
  | zero =>
    rw [line_zero,map_one,Finset.sum_range_one,line_zero,map_one,one_mul,pow_one,
      ThomComoduleSpec.strict,coeff_succ_mul_X]
    simp [unitSeries]
  | succ i =>
    rw [line_succ,aeval_X,compose,coeff_subst' hd,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (i+2+1))]
    · rw [Finset.sum_range_succ']
      simp only [h,smul_eq_mul,coeff_zero_eq_constantCoeff,
        show PowerSeries.constantCoeff (ThomComoduleSpec.strict a) = 0 by simp [ThomComoduleSpec.strict],
        zero_mul,add_zero]
    · intro j hj
      change j ∈ Finset.range (i+2+1)
      rw [Finset.mem_range]
      by_contra! hj'
      apply hj
      simp [ThomComoduleSpec.strict,mul_pow,coeff_mul_X_pow',show ¬ j ≤ i+2 by omega]

lemma right_split (i : ℕ) :
    aeval (splitMap p (MvPolynomial.X : ℕ → DoublePoly p)) (linePoly p i) =
      rightPoly p (splitHom p (linePoly p i)) := (evalSplit _ _).symm

lemma map_strict {K R : Type} [CommRing K] [CommRing R] (f : K →+* R) (x : ℕ → K) :
    PowerSeries.map f (ThomComoduleSpec.strict x) = ThomComoduleSpec.strict (f ∘ x) := by
  rw [ThomComoduleSpec.strict,ThomComoduleSpec.strict,map_mul,PowerSeries.map_X]
  congr 1
  ext i
  rw [PowerSeries.coeff_map]
  cases i <;> simp [unitSeries]

include hp in
theorem line_evaluation (ht : PolynomialTest test) (gen : GeneratorLaws N)
    (h : regular N L) (eqv : equivariance) (w : Word) (k : ℕ) :
    evaluate L test w (linePoly p k) =
      ∑ l ∈ Finset.range (k+1), coefficient p l (k+1) w • splitHom p (linePoly p l) := by
  have hd : additive p (leftPoly p ∘ universalD p) := by
    intro i hi
    simp [universalD,part,hi]
  rw [← extract_point hp test w h,series hp gen h eqv _ _ hd,line_subst,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he : ThomComoduleSpec.strict (leftPoly p ∘ universalD p) =
      PowerSeries.map (leftPoly p).toRingHom (ThomComoduleSpec.strict (universalD p)) :=
    (map_strict (leftPoly p).toRingHom _).symm
  rw [right_split,mul_comm,he,← map_pow,PowerSeries.coeff_map]
  change extract hp test w (leftPoly p _ * rightPoly p _) = _
  rw [extract_mul,D_power hp test ht]

include hp in
theorem line_slice (ht : PolynomialTest test) (gen : GeneratorLaws N)
    (h : regular N L) (eqv : equivariance) (w : Word) {k l : ℕ}
    (hd : degree p (dim l) w = dim k) (t : ThomHomologySpec.Mono 1 k) :
    evaluate L test w (mono p t.val) =
      coefficient p l (k+1) w • splitHom p (linePoly p l) := by
  rw [ThomHomology.oneWord_unique k t]
  change evaluate L test w (linePoly p k) = _
  rw [line_evaluation hp test ht gen h eqv,Finset.sum_eq_single l]
  · intro j _ hj
    rw [ThomWordAction.coeffScalar hp,ThomWordAction.sliced,
      ite_eq_right (by unfold degree dim ThomHomologySpec.deg at hd; omega),zero_smul]
  · intro hn
    rw [Finset.mem_range] at hn
    unfold degree dim ThomHomologySpec.deg at hd
    omega

end Extraction
section Detection

open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open OrdinarySpec P202Specs.UniversalCoefficientsCohomology P202Specs.SingularChains
open ThomHomologySpec (HZ T)
set_option maxHeartbeats 1000000

lemma point_back_inj (p n : ℕ) (Y : BasedSpace.{0}) :
    Function.Injective (BocksteinSpec.back (projection sing (pt Y)) (ZMod p) n) := by
  let r : Y.space ⟶ (pt Y).sub := TopCat.ofHom ⟨fun _ => ⟨Y.point,rfl⟩,continuous_const⟩
  have hr : (pt Y).inclusion ≫ r = 𝟙 _ := by
    ext u
    exact (show u.val = Y.point from u.property).symm
  let i := P202Specs.RelativeSingularChains.inclusion sing (pt Y)
  have hi : i ≫ sing.map r = 𝟙 _ := by
    unfold i P202Specs.RelativeSingularChains.inclusion
    rw [← sing.map_comp,hr,sing.map_id]
  have hz : i ≫ (𝟙 _ - sing.map r ≫ i) = 0 := by
    rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,hi,Category.id_comp,sub_self]
  let s := cokernel.desc i _ hz
  have hs : s ≫ projection sing (pt Y) = 𝟙 _ := by
    apply (cancel_epi (cokernel.π i)).mp
    change cokernel.π i ≫ cokernel.desc i _ hz ≫ cokernel.π i = _
    rw [cokernel.π_desc_assoc,Preadditive.sub_comp,Category.id_comp,Category.assoc,
      cokernel.condition,Limits.comp_zero,sub_zero,Category.comp_id]
  let F := (contra (ZMod p)) ⋙ HomologicalComplex.homologyFunctor
    (ModuleCat ℤ) (ComplexShape.up ℤ) (n : ℤ)
  change Function.Injective (F.map (projection sing (pt Y)).op)
  apply Function.LeftInverse.injective (g := F.map s.op)
  intro v
  exact ConcreteCategory.congr_hom (show F.map (projection sing (pt Y)).op ≫ F.map s.op =
    𝟙 _ by rw [← F.map_comp,← op_comp,hs,op_id,F.map_id]) v

lemma line_span (hp : p.Prime) {A : Utower} (t : ThomHomologySpec.Tables A)
    (i : ℕ) (ho : Subsingleton (HZ (T A 1) (2*i+1)))
    (u : Coh p (pt (A.level 1)) (dim i))
    (hu : ∀ j, lineEval u (t 1 i (by decide) j) = 1)
    (v : Coh p (pt (A.level 1)) (dim i)) :
    ∃ n : ℕ, v = n • u := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let x := t 1 i (by decide) (ThomHomology.oneWord i)
  let s := lineEval v x
  refine ⟨s.val,?_⟩
  have free : Module.Free ℤ (HZ (T A 1) (2*i+1)) := Module.Free.of_subsingleton _ _
  apply point_back_inj p (dim i) (A.level 1)
  have inj : Function.Injective (evaluation ℤ (ZMod p) (sing.obj (T A 1)) (dim i)) := by
    rw [show dim i = 2*i+1+1 by unfold dim ThomHomologySpec.deg; omega]
    exact ThomShufflePairing.eval_inj p (2*i+1) (A.level 1)
  apply inj
  apply (t 1 i (by decide)).ext
  intro j
  rw [ThomHomology.oneWord_unique i j]
  rw [map_nsmul,map_nsmul,LinearMap.smul_apply]
  change s = s.val • lineEval u (t 1 i (by decide) (ThomHomology.oneWord i))
  rw [hu,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

def LinearLetters (a : ∀ X : Pair.{0}, Letters p X) :=
  ∀ X i n (s : ℕ) (v : Coh p X n), a X i n (s • v) = s • a X i n v

lemma linear_sq (S : SteenrodSpec.Squares) : LinearLetters (squareLetters S) := by
  intro X i n s v
  simp only [squareLetters,map_nsmul]

lemma linear_odd (h : p ≠ 2) (Q : Powers.{0} p) (β : Beta.{0} p) :
    LinearLetters (powerLetters h Q β) := by
  intro X i n s v
  unfold powerLetters
  split <;> rw [map_nsmul,ThomWordAction.regrade_nsmul]

lemma run_scale {a : ∀ X : Pair.{0}, Letters p X} (ha : LinearLetters a)
    {X : Pair.{0}} {n : ℕ} (v : Coh p X n) (w : Word) (s : ℕ) :
    run (a X) (s • v) w = s • run (a X) v w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [run,run,ih,ha,ThomWordAction.regrade_nsmul]

lemma run_shift {X : Pair.{0}} {n m j : ℕ} (a : Letters p X) (v : Coh p X n) (w : Word)
    (e : n = m) (h : degree p m w = j) :
    regrade h (run a (regrade e v) w) =
      regrade (show degree p n w = j by rw [e,h]) (run a v w) := by
  subst m
  rfl

lemma eval_scale {Y : BasedSpace.{0}} {n : ℕ} (v : Coh p (pt Y) n)
    (s : ℕ) (z : HZ Y.space n) :
    lineEval (s • v) z = s • lineEval v z := by
  unfold lineEval
  rw [map_nsmul,map_nsmul,LinearMap.smul_apply]

def BasisAction (L : Comodule N.toCoalgebra Exp) (test : B p → Fn p)
    (a : ∀ X : Pair.{0}, Letters p X) {A : Utower} (t : ThomHomologySpec.Tables A)
    (ι : Chart p A) (r : ℕ) (hr : 0 < r) (k : ℕ) (i : ThomHomologySpec.Mono r k) : Prop :=
  ∀ l (w : Word), (p = 2 → 0 ∉ w) →
    ∀ h : degree p (ThomHomologySpec.deg r l) w = ThomHomologySpec.deg r k,
      ∃ y : ThomHomologySpec.B A r l,
        evaluate L test w (mono p i.val) =
          splitHom p (ι r l hr (red p A r l y)).val ∧
        ∀ u : Coh p (pt (A.level r)) (ThomHomologySpec.deg r l),
          lineEval (regrade h (run (a (pt (A.level r))) u w)) (t r k hr i) =
            lineEval u y

lemma line_action (hp : p.Prime) (gen : GeneratorLaws N) (h : regular N L) (eqv : equivariance)
    {test : B p → Fn p} (ht : PolynomialTest test)
    {a : ∀ X : Pair.{0}, Letters p X} (ha : LinearLetters a)
    {A : Utower} {R : ThomRingSpec.Ring A} {c : RankOneSpec.Coordinate A R}
    {t : ThomHomologySpec.Tables A} {d : ThomHomologySpec.StructureMaps A} {ι : Chart p A}
    (hs : stable c t d ι) (ho : ∀ i, Subsingleton (HZ (T A 1) (2*i+1)))
    (u : Coh p (pt (A.level 1)) 2) (ev : Pairing p A)
    (he : ∀ i v z, ev i v (red p A 1 i z) = lineEval v z)
    (cup : Cups p (pt (A.level 1))) (hc : IsCup cup)
    (hn : ∀ l j, ev l (regrade (show (l+1)*2 = dim l by unfold dim ThomHomologySpec.deg; omega)
      (iterateCup cup u l)) (red p A 1 l (t 1 l (by decide) j)) = 1)
    (hm : computes t u ev (a (pt (A.level 1)))) (k : ℕ) (i : ThomHomologySpec.Mono 1 k) :
    BasisAction L test a t ι 1 (by decide) k i := by
  intro l w hw hd
  let : NeZero p := ⟨hp.ne_zero⟩
  let s := coefficient p l (k+1) w
  let z := t 1 l (by decide) (ThomHomology.oneWord l)
  refine ⟨s.val • z,?_,?_⟩
  · obtain ⟨_,_,_,hi,_⟩ := hs
    rw [line_slice hp test ht gen h eqv w hd i,map_nsmul,map_nsmul,
      Submodule.coe_smul_of_tower,map_nsmul]
    unfold z
    rw [hi]
    change s • splitHom p (linePoly p l) = s.val • splitHom p (linePoly p l)
    exact (Nat.cast_smul_eq_nsmul (ZMod p) s.val _ |>.symm.trans
      (by rw [ZMod.natCast_zmod_val])).symm
  intro v
  have e : (l+1)*2 = dim l := by unfold dim ThomHomologySpec.deg; omega
  have norm (j) : lineEval (regrade e (iterateCup cup u l)) (t 1 l (by decide) j) = 1 :=
    (he _ _ _).symm.trans (hn l j)
  obtain ⟨n,rfl⟩ := line_span hp t l (ho l) _ norm v
  have eh : degree p ((l+1)*2) w = dim k := by rw [e]; exact hd
  have hv := hm cup hc l k i w hw
  rw [dite_eq_left eh,he] at hv
  rw [run_scale ha,ThomWordAction.regrade_nsmul,run_shift,eval_scale,hv,eval_scale]
  change n • s = n • lineEval (regrade e (iterateCup cup u l)) (s.val • z)
  congr 1
  have hz : lineEval (regrade e (iterateCup cup u l)) z = 1 := norm _
  unfold lineEval at hz ⊢
  rw [map_nsmul,hz,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

end Detection

open ModOperationsSpec TheoriesSpec OrdinarySpectrumSpec ExactSpec IndexGeometry.TOP05.Sequential
open Cohomology

def BlockStep (a : ∀ X : Pair.{0}, Letters p X) : Prop :=
  ∀ (N : Model p) (L : Comodule N.toCoalgebra Exp) (test : B p → Fn p),
    p.Prime → GeneratorLaws N → regular N L → PolynomialTest test →
    ∀ (A : Utower) (R : ThomRingSpec.Ring A) (c : RankOneSpec.Coordinate A R)
      (t : ThomHomologySpec.Tables A) (d : ThomHomologySpec.StructureMaps A) (ι : Chart p A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ThomHomologySpec.blocks A R t → reducedTables p A R c t → stable c t d ι →
    ∀ r (hr : 0 < r) k l (m : ThomHomologySpec.Mono r k) (n : ThomHomologySpec.Mono 1 l)
      (z : ThomHomologySpec.Mono (r+1) (k+l)),
      z.val = m.val + n.val →
      ThomHomologySpec.Product A R r 1 k l (t r k hr m) (t 1 l (by decide) n)
        (t (r+1) (k+l) (Nat.succ_pos _) z) →
      BasisAction L test a t ι r hr k m → BasisAction L test a t ι 1 (by decide) l n →
      BasisAction L test a t ι (r+1) (Nat.succ_pos _) (k+l) z

lemma comparison_of_step (hp : p.Prime) (poly : polynomialThom) (eqv : equivariance)
    {N : Model p} (gen : GeneratorLaws N) {test : B p → Fn p} (ht : PolynomialTest test)
    {a : ∀ X : Pair.{0}, Letters p X} (ha : LinearLetters a) (step : graded → BlockStep a) (gr : graded) :
    ThomStableCoactionSpec.comparison N test a := by
  have reg := regular_split hp N
  refine ⟨_,reg,universal_formula hp gen reg eqv,?_⟩
  intro A R hf hb hc hw c x t _ bl redT u ev he cup norm hm d hd
  obtain ⟨ι,hι⟩ := chart poly c t redT d hd
  obtain ⟨_,_,_,_,hall⟩ := ThomHomology.calculation
  obtain ⟨_,_,_,h⟩ := hall A R hf hb hc hw c
  obtain ⟨v,hv⟩ := cup
  have one := line_action hp gen reg eqv ht ha hι (h 1 (by decide)).1 u ev he v hv
    (fun i => (norm v hv i).1) hm
  have all : ∀ r hr k i, BasisAction (splitComodule hp N) test a t ι r hr k i := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact one
    | succ r hr ih =>
      intro k i
      obtain ⟨b,j,m,n,e,eq⟩ := ThomHomology.splitMono r k i
      subst k
      obtain ⟨z,hz,prod⟩ := bl r 1 b j hr (by decide) m n
      have ez : z = i := Subtype.ext (hz.trans eq.symm)
      subst z
      exact step gr N _ test hp gen reg ht A R c t d ι hf hb hc hw bl redT hι
        r hr b j m n i eq prod (ih b m) (one j n)
  exact ⟨ι,hι,detects_of_basis hι test a (fun r k l hr w hv hd i => all r hr k i l w hv hd)⟩

open EMRepresentSpec MilnorSpec MilnorExpansionSpec MilnorProductSpec
lemma matched_of_step (hp : p.Prime) (poly : polynomialThom) (eqv : equivariance)
    {letters : ∀ X : Pair.{0}, Letters p X} (ha : LinearLetters letters)
    (step : graded → BlockStep letters) (gr : graded) {ι : Family.{0}} {A : ∀ n, Action p n}
    (h : realized ι p A) : matched letters ι A := by
  obtain ⟨P,pre,spec,M,comm,S,π,u,m,a,s,e,t,nat,d,hd,hev,cmp,pres,ex,c,ξ,τ,hn,N,gen,tr⟩ := h
  refine ⟨P,pre,spec,M,comm,S,π,u,m,a,s,e,t,nat,d,hd,hev,cmp,pres,ex,c,ξ,τ,hn,N,gen,tr,?_⟩
  intro f hf
  letI := P.derived
  letI := P.braiding
  exact comparison_of_step hp poly eqv gen (realized_test hp hn tr ⟨f,hf⟩) ha step gr

lemma decomposition_of_steps
    (sq : ∀ S : SteenrodSpec.Squares, graded → BlockStep (squareLetters S))
    (odd : ∀ p : ℕ, Nat.Prime p → Odd p → ∀ (hp : p ≠ 2)
      (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B → graded → BlockStep (powerLetters hp P B)) :
    decomposition := by
  intro hm poly sp eqv gr re co
  obtain ⟨a,b,c,d,e⟩ := ingredients hm sp gr re co
  refine ⟨a,b,c,d,e,?_⟩
  intro ι _ _ _ _
  exact ⟨fun S => matched_of_step Nat.prime_two poly eqv (linear_sq S) (sq S) gr,
    fun p hp ho h P B hP hB => matched_of_step hp poly eqv (linear_odd h P B)
      (odd p hp ho h P B hP hB) gr⟩


def readTensor (test : B p → Fn p) (w : Word) :
    Tensor p (B p) Exp →ₗ[ZMod p] Poly p :=
  Finsupp.linearCombination (ZMod p) (fun z => monomial z.2 (test z.1 w))

lemma read_basis (test : B p → Fn p) (w : Word) (x : B p) (m : Exp) :
    readTensor test w (b p (x,m)) = monomial m (test x w) := by
  simp [readTensor,b]

lemma read_product (hp : p.Prime) {test : B p → Fn p} (ht : PolynomialTest test)
    (w : Word) (m : Exp) (N : Model p) (x y : Tensor p (B p) Exp)
    (hx : ∀ z ∈ x.support, P z.1) (hy : ∀ z ∈ y.support, P z.1) :
    (readTensor test w (tensorMul N x y)).coeff m =
      splitSum p w (fun u v => (readTensor test u x * readTensor test v y).coeff m) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [tensor_bil]
  refine vector_induction x (by simp [bil_zeroL,MilnorConvolution.cz]) ?_ ?_ ?_
  · intro i j hi hj
    simp only [bil_addL,map_add,add_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hi,hj,MilnorProduct.splitAdd]
  · intro s i hi
    simp only [bil_smulL,map_smul,smul_mul_assoc,coeff_smul,smul_eq_mul,hi,MilnorProduct.splitScale]
  intro i hi
  refine vector_induction y (by simp [bil_zeroR,MilnorConvolution.cz]) ?_ ?_ ?_
  · intro i j hi hj
    simp only [bil_addR,map_add,mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hi,hj,MilnorProduct.splitAdd]
  · intro s i hi
    simp only [bil_smulR,map_smul,mul_smul_comm,coeff_smul,smul_eq_mul,hi,MilnorProduct.splitScale]
  intro j hj
  rw [bil_b,plusP_mul N _ _ (hx i hi) (hy j hj),ten_basis]
  have mul := ht.mul i.1 j.1 (hx i hi) (hy j hj)
  obtain ⟨i,a⟩ := i
  obtain ⟨j,d⟩ := j
  change test (plusP i j) = _ at mul
  simp only [read_basis,mul,monomial_mul_monomial,coeff_monomial]
  split <;> simp_all only [if_true,if_false,MilnorConvolution.cz,convolution]

lemma evaluate_mul (hp : p.Prime) {test : B p → Fn p} (ht : PolynomialTest test)
    (reg : regular N L) (w : Word) (m : Exp) (f g : Poly p) :
    (evaluate L test w (f*g)).coeff m =
      splitSum p w (fun u v => (evaluate L test u f * evaluate L test v g).coeff m) := by
  have h (v : Word) (a : Poly p) : evaluate L test v a = readTensor test v (rho L a) :=
    evaluate_eq L test v a
  simp only [h,rho_mul reg]
  exact read_product hp ht w m N _ _ (coact_support reg _) (coact_support reg _)


lemma rho_degree (gr : graded) (reg : regular N L) (i : Exp) :
    SupportedOn (fun z => MilnorGradedModelSpec.deg z.1 + 2 * ThomHomologySpec.weight z.2 =
      2 * ThomHomologySpec.weight i) (rho L (mono p i)) := by
  have hh : splitHom p (mono p i) ∈ ThomComoduleSpec.homogeneous p (ThomHomologySpec.weight i) := by
    rw [← scales_iff]
    intro K _ _ r x
    rw [evalSplit,evalSplit,gr]
    exact scaleMono r _ i 1
  rw [ThomComoduleSpec.homogeneous,mem_restrictSupport_iff] at hh
  apply SupportedOn.extend
  intro a ha z hz
  have h := L.graded a z hz
  change N.toCoalgebra.deg z.1 + L.deg z.2 = L.deg a at h
  have he : ThomHomologySpec.weight a = ThomHomologySpec.weight i := hh ha
  rw [N.degree,reg.1,reg.1,he] at h
  exact h

lemma evaluate_zero (gr : graded) (reg : regular N L) {test : B p → Fn p}
    (ht : PolynomialTest test) (w : Word) {r k : ℕ} (i : ThomHomologySpec.Mono r k)
    (h : ∀ l, degree p (ThomHomologySpec.deg r l) w ≠ ThomHomologySpec.deg r k) :
    evaluate L test w (mono p i.val) = 0 := by
  unfold evaluate Finsupp.sum
  apply Finset.sum_eq_zero
  intro z hz
  have hd := rho_degree gr reg i.val z hz
  have hw : weight p w ≠ MilnorGradedModelSpec.deg z.1 := by
    intro e
    apply h (ThomHomologySpec.weight z.2)
    unfold degree ThomHomologySpec.deg
    rw [e]
    rw [i.property.1] at hd
    omega
  simp only [ht.supported _ _ hw,mul_zero,map_zero]


open MilnorConvolutionSpec (takePower)

lemma split_lift {I : Type*} (Q : (I → ZMod p) → Prop)
    (zero : Q 0) (add : ∀ f g, Q f → Q g → Q (f+g))
    (neg : ∀ f, Q f → Q (-f)) (w : Word) (hw : p = 2 → 0 ∉ w)
    (F : Word → Word → I → ZMod p)
    (each : ∀ u v, (p = 2 → 0 ∉ u) → (p = 2 → 0 ∉ v) →
      weight p u + weight p v = weight p w → Q (F u v)) :
    Q (fun i => splitSum p w (fun u v => F u v i)) := by
  induction w generalizing F with
  | nil => exact each [] [] (by simp) (by simp) rfl
  | cons j w ih =>
    have hw' : p = 2 → 0 ∉ w := fun h h' => hw h (List.mem_cons_of_mem _ h')
    cases j with
    | zero =>
      have hp : p ≠ 2 := fun e => hw e (by simp)
      simp only [splitSum,ite_eq_right hp]
      refine add (fun i => splitSum p w (fun u v => F (0::u) v i))
        (fun i => splitSum p w (fun u v => (-1)^weight p u * F u (0::v) i)) ?_ ?_
      · apply ih hw' (fun u v => F (0::u) v)
        intro u v hu hv e
        exact each _ _ (by simp [hp]) hv (by rw [weight,weight]; omega)
      apply ih hw' (fun u v i => (-1)^weight p u * F u (0::v) i)
      intro u v hu hv e
      have h := each u (0::v) hu (by simp [hp]) (by rw [weight,weight]; omega)
      rcases neg_one_pow_eq_or (R := ZMod p) (weight p u) with he|he
      · simpa [he] using h
      · simp only [he,neg_one_mul]
        exact neg _ h
    | succ j =>
      let s := Finset.HasAntidiagonal.antidiagonal (j+1)
      let f := fun (t : ℕ × ℕ) (i : I) =>
        splitSum p w (fun u v => F (takePower t.1 u) (takePower t.2 v) i)
      have h (t : ℕ × ℕ) (ht : t ∈ s) : Q (f t) := by
        have et : t.1+t.2 = j+1 := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
        apply ih hw' (fun u v => F (takePower t.1 u) (takePower t.2 v))
        intro u v hu hv e
        refine each _ _ ((MilnorProduct.validPower ..).mpr hu)
          ((MilnorProduct.validPower ..).mpr hv) ?_
        rw [MilnorConvolution.wt,MilnorConvolution.wt,weight,shift]
        split
        · omega
        · rw [ite_eq_right (Nat.succ_ne_zero j),← et,mul_add,add_mul]
          omega
      suffices hs : Q (∑ t ∈ s, f t) by
        convert hs using 1
        funext i
        rw [Finset.sum_apply,splitSum]
      clear_value s
      induction s using Finset.induction_on with
      | empty => simpa using zero
      | @insert t s ht hs =>
        rw [Finset.sum_insert ht]
        exact add _ _ (h t (by simp)) (hs fun x hx => h x (Finset.mem_insert_of_mem hx))


section Assembly
variable {A : Utower} {r k l : ℕ}
open ThomBlockCartanSpec (Inputs)

def recordLift (ι : Chart p A) (hr : 0 < r) (l : ℕ) :
    ThomHomologySpec.B A r l →+ (Exp ⊕ Inputs p A r l → ZMod p) where
  toFun y := Sum.elim (fun m => (splitHom p (ι r l hr (red p A r l y)).val).coeff m)
    (fun u => lineEval u y)
  map_zero' := by
    funext i
    cases i with
    | inl => simp
    | inr => simp only [Sum.elim_inr,Pi.zero_apply,lineEval,map_zero]
  map_add' y z := by
    funext i
    cases i with
    | inl => simp
    | inr => simp only [Sum.elim_inr,Pi.add_apply,lineEval,map_add]

lemma combine_lifts (ι : Chart p A) (hr : 0 < r) (l : ℕ)
    {test : B p → Fn p} (hp : p.Prime) (ht : PolynomialTest test)
    (reg : regular N L) (f g : Poly p) (w : Word) (hw : p = 2 → 0 ∉ w)
    (F : Word → Word → Inputs p A r l → ZMod p)
    (each : ∀ u v, (p = 2 → 0 ∉ u) → (p = 2 → 0 ∉ v) →
      weight p u + weight p v = weight p w →
      ∃ y : ThomHomologySpec.B A r l,
        evaluate L test u f * evaluate L test v g =
          splitHom p (ι r l hr (red p A r l y)).val ∧
        ∀ x, F u v x = lineEval x y) :
    ∃ y : ThomHomologySpec.B A r l,
      evaluate L test w (f*g) = splitHom p (ι r l hr (red p A r l y)).val ∧
      ∀ x, splitSum p w (fun u v => F u v x) = lineEval x y := by
  let D := recordLift ι hr l
  let G := fun u v => Sum.elim
    (fun m : Exp => (evaluate L test u f * evaluate L test v g).coeff m) (F u v)
  have h : (fun i => splitSum p w (fun u v => G u v i)) ∈ D.range := by
    apply split_lift (fun f => f ∈ D.range) D.range.zero_mem
      (fun _ _ => D.range.add_mem) (fun _ => D.range.neg_mem) w hw G
    intro u v hu hv e
    obtain ⟨y,hy,hx⟩ := each u v hu hv e
    refine ⟨y,?_⟩
    funext j
    cases j with
    | inl m => exact congrArg (fun t : Poly p => t.coeff m) hy.symm
    | inr x => exact (hx x).symm
  obtain ⟨y,hy⟩ := h
  refine ⟨y,?_,fun x => (congrFun hy (.inr x)).symm⟩
  apply MvPolynomial.ext
  intro m
  rw [evaluate_mul hp ht reg]
  exact (congrFun hy (.inl m)).symm

end Assembly

open scoped TensorProduct
open CategoryTheory
open ThomHomologySpec (T HZ)
open P202Specs.SingularChains
open ThomHomologySpec (deg) in
lemma product_linear {A : Utower} (R : ThomRingSpec.Ring A) (r s k l : ℕ) :
    ∃ f : (ThomHomologySpec.B A r k ⊗[ℤ] ThomHomologySpec.B A s l) →+
        ThomHomologySpec.B A (r+s) (k+l),
      ∀ x y, ThomHomologySpec.Product A R r s k l x y (f (x ⊗ₜ[ℤ] y)) := by
  let n := ThomHomologySpec.deg r k + ThomHomologySpec.deg s l
  let F := homologyFunctor ℤ ℤ (n : ℤ)
  let j := (SmashSpec.forgetK (A.level r) (A.level s)).map
  let m := ThomHomology.blockMorphism R r s
  letI h : IsIso (F.map j) := ThomHomology.forgetIso _ _ n
  let C := JointGeometry.Homology.Specs.homologyCross ℤ (T A r) (T A s) (ThomHomologySpec.deg r k) (ThomHomologySpec.deg s l)
  let U := (inv (F.map j)).hom.comp C
  let V := (F.map m).hom.comp U
  have shift (b : ℕ) (e : n = b) :
      ∃ f : (ThomHomologySpec.B A r k ⊗[ℤ] ThomHomologySpec.B A s l) →+ HZ (T A (r+s)) b,
      ∀ z, HEq (V z) (f z) := by
    subst b
    exact ⟨V.toAddMonoidHom,fun _ => HEq.rfl⟩
  obtain ⟨f,hf⟩ := shift (ThomHomologySpec.deg (r+s) (k+l)) (by unfold n ThomHomologySpec.deg; omega)
  refine ⟨f,fun x y => ⟨h,U (x ⊗ₜ[ℤ] y),?_,hf _⟩⟩
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (F.map j)) (C (x ⊗ₜ[ℤ] y))

lemma chart_product {A : Utower} {R : ThomRingSpec.Ring A}
    {c : RankOneSpec.Coordinate A R} {t : ThomHomologySpec.Tables A}
    {d : ThomHomologySpec.StructureMaps A} {ι : Chart p A}
    (hs : stable c t d ι) {r s k l : ℕ} (hr : 0 < r) (hv : 0 < s)
    (x : ThomHomologySpec.B A r k) (y : ThomHomologySpec.B A s l) :
    ∃ z, ThomHomologySpec.Product A R r s k l x y z ∧
      (ι (r+s) (k+l) (Nat.add_pos_left hr s) (red p A (r+s) (k+l) z)).val =
      (ι r k hr (red p A r k x)).val * (ι s l hv (red p A s l y)).val := by
  obtain ⟨f,hf⟩ := product_linear R r s k l
  refine ⟨_,hf x y,?_⟩
  have table := hs.choose_spec.choose_spec.2.2.2.2
  have hx : x ∈ Submodule.span ℤ (Set.range (t r k hr)) := by rw [Module.Basis.span_eq]; trivial
  have hy : y ∈ Submodule.span ℤ (Set.range (t s l hv)) := by rw [Module.Basis.span_eq]; trivial

  let q := fun (x : ThomHomologySpec.B A r k) (y : ThomHomologySpec.B A s l) =>
    (ι (r+s) (k+l) (Nat.add_pos_left hr s) (red p A (r+s) (k+l) (f (x ⊗ₜ[ℤ] y)))).val =
      (ι r k hr (red p A r k x)).val * (ι s l hv (red p A s l y)).val
  refine int_span (q := fun a => q a y) ?_ (by simp [q]) ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    refine int_span (q := q (t r k hr i)) ?_ (by simp [q]) ?_ ?_ hy
    · rintro _ ⟨j,rfl⟩
      obtain ⟨z,hz,eq⟩ := table r s k l hr hv i j
      unfold q
      rw [(ThomHomology.product_unique A R r s k l _ _).unique (hf _ _) hz,eq]
    · intro a b u v
      unfold q at *
      rw [TensorProduct.tmul_add,map_add,map_add,map_add,Submodule.coe_add,u,v,
        map_add,map_add,Submodule.coe_add,mul_add]
    · intro a u
      unfold q at *
      rw [TensorProduct.tmul_neg,map_neg,map_neg,map_neg,Submodule.coe_neg,u,
        map_neg,map_neg,Submodule.coe_neg,mul_neg]
  · intro a b u v
    unfold q at *
    rw [TensorProduct.add_tmul,map_add,map_add,map_add,Submodule.coe_add,u,v,
      map_add,map_add,Submodule.coe_add,add_mul]
  · intro a u
    unfold q at *
    rw [TensorProduct.neg_tmul,map_neg,map_neg,map_neg,Submodule.coe_neg,u,
      map_neg,map_neg,Submodule.coe_neg,neg_mul]

end IndexGeometry.TOP05.ThomStableCoaction
namespace IndexGeometry.TOP05.ThomStableCoaction
open ThomLevels ThomComoduleSpec ThomStableCoactionSpec
open ThomWordActionSpec UniversalHomologySpec OddPowerSpec SmashSpec ProductSpec
open P202Specs.RelativeSingularChains
open EMRepresentSpec ModOperationsSpec TheoriesSpec OrdinarySpectrumSpec ExactSpec IndexGeometry.TOP05.Sequential
open Cohomology CategoryTheory JointGeometry.Spectra.Specs MilnorDetectionSpec
open MilnorProduct.Detection
open ThomBlockCartanSpec (Inputs td Fits CartanPairing)
open scoped TensorProduct
open ThomHomologySpec (T HZ)
variable {p : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma levelCells (A : Utower) (r : ℕ) : Nonempty (Spaces.basedCells (A.level r)) := by
  obtain ⟨i,hi⟩ := A.vertex r
  exact ⟨(A.U r).cw,i,hi.symm ▸ Set.mem_singleton (A.pt r)⟩

section Expansion
open ProductTheorems
open P202Specs.AlexanderWhitney (Diagonal)
open P202Specs.RelativeCupProduct (HR relativePullback)
open Top03Specs.RelativeCohomologyKunneth (CohomologySum)
variable [Fact p.Prime] {X Y : BasedSpace.{0}}
  (hx : basedCW X) (hy : basedCW Y)
include hx hy

lemma exterior_eq {i j : ℕ} (x : H X (ZMod p) i) (y : H Y (ZMod p) j)
    (z : H (smash X Y) (ZMod p) (i+j))
    (μ : CrossOp (pt X) (pt Y) (ZMod p) (ZMod p) (ZMod p) i j)
    (hm : RepresentsCross _ _ (zMul p) i j μ)
    (hz : hPull (forgetK X Y) (ZMod p) (i+j) (μ x y) =
      hPull (collapse X Y) (ZMod p) (i+j) z) :
    z = exteriorZ hx hy x y := by
  have h := (EMSmashDetection.comparison X Y hx hy).2.2 (ZMod p)
  have hf : fatEquiv hx hy (ZMod p) (i+j) z = μ x y :=
    (EMExternal.bijective _ _ h.2.2.2.1).1 ((fatEquiv_eq hx hy _ _ z).trans hz.symm)
  obtain ⟨ν,hn,_⟩ := OrdinaryProducts.crossClasses (absPair X.space) (absPair Y.space)
    (ZMod p) (ZMod p) (ZMod p) (zMul p) i j (.inl ⟨isOpen_empty,isOpen_empty⟩)
  apply restrict_injective hx hy _ _
  rw [restrict_cross hx hy ν hn (exteriorZ_spec hx hy x y)]
  change hPull (fromProduct X Y) _ _ (fatEquiv hx hy _ _ z) = _
  rw [hf]
  exact OrdinaryProducts.crossClassNatural (fromAbs X) (fromAbs Y) _ _ _ (zMul p)
    i j ν μ (.inl ⟨isOpen_empty,isOpen_empty⟩) hn hm x y

lemma exterior_induction (fin : ∀ n, Finite (H Y (ZMod p) n))
    (Q : ∀ n, H (smash X Y) (ZMod p) n → Prop)
    (zero : ∀ n, Q n 0) (add : ∀ n x y, Q n x → Q n y → Q n (x+y))
    (ext : ∀ i j (x : H X (ZMod p) i) (y : H Y (ZMod p) j),
      Q (i+j) (exteriorZ hx hy x y)) (n : ℕ) (v : H (smash X Y) (ZMod p) n) :
    Q n v := by
  obtain ⟨h,c,φ,ψ,nat,all,_⟩ := OrdinaryProducts.reducedKunneth.{0,0} (ZMod p)
  obtain ⟨sur,form⟩ := all X Y hx hy
  have hf : finiteCohomology (ZMod p) (pt Y) := by
    intro d
    letI := fin d
    letI := Finite.of_surjective _ (c (pt Y) d).surjective
    exact Module.Finite.of_finite
  let L (n : ℕ) := (c (pt (smash X Y)) n).symm.toAddMonoidHom.comp
    (ψ X Y hx hy n).toAddMonoidHom
  suffices main : ∀ d (w : CohomologySum (ZMod p) (pt X) (pt Y) d), Q d (L d w) by
    obtain ⟨w,hw⟩ := (sur (.inr (.inr hf)) n).2 (c _ _ v)
    simpa only [L,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
      AddEquiv.coe_toAddMonoidHom,hw,AddEquiv.symm_apply_apply] using main n w
  intro d w
  induction w using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero _
  | add a b ha hb => rw [map_add]; exact add _ _ _ ha hb
  | of t w =>
    obtain ⟨⟨i,j⟩,rfl⟩ := t
    let f := DirectSum.lof (ZMod p) (Diagonal (i+j))
      (fun t => Top03Specs.RelativeCohomologyKunneth.CohomologySummand (ZMod p) (pt X) (pt Y) t.val)
      ⟨(i,j),rfl⟩
    change Q (i+j) (L (i+j) (f w))
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]; exact zero _
    | add a b ha hb => rw [map_add,map_add]; exact add _ _ _ ha hb
    | tmul a b =>
      obtain ⟨x,rfl⟩ := (c (pt X) i).surjective a
      obtain ⟨y,rfl⟩ := (c (pt Y) j).surjective b
      obtain ⟨μ,hm,he⟩ := (form i j).2
      apply (exterior_eq hx hy x y _ μ hm ?_).symm ▸ ext i j x y
      apply (c (kFat X Y) (i+j)).injective
      rw [(nat _ _).2,(nat _ _).2]
      simp only [L,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply]
      exact (he x y).symm
end Expansion
section Low
open P202.Cellular P202Specs.CellularChains P202Specs.CellularComparison
open P202.Homology.CellularComparison P202Specs.SingularChains
open ThomLevels.CellAssembly OrdinarySpec P202Specs.UniversalCoefficientsCohomology
open HomologicalComplex CategoryTheory.Limits
variable {A : Utower} {r : ℕ}

lemma bottomCells (A : Utower) (hr : 0 < r) :
    ∃ w : CWStructure (A.level r), letI := w
      Subsingleton (Cell (A.level r) 0) ∧ IsEmpty (Cell (A.level r) 1) := by
  let M := Grassmann.Tower.models ℂ r
  let := M.cw
  obtain ⟨w,hw⟩ := ThomHomology.schubertAtlas A r
  let := w
  refine ⟨w,?_,?_⟩
  · obtain ⟨tag,inj,deg⟩ := hw 0
    have eq (x) : tag x = none := by
      have e := deg x
      cases h : tag x with
      | none => rfl
      | some a =>
        rw [h,BaseStage.deg,fiberDim,Complex.finrank_real_complex] at e
        omega
    exact ⟨fun a b => inj ((eq a).trans (eq b).symm)⟩
  · obtain ⟨tag,_,deg⟩ := hw 1
    constructor
    intro x
    have e := deg x
    cases h : tag x with
    | none => rw [h,BaseStage.deg] at e; contradiction
    | some a =>
      rw [h,BaseStage.deg,fiberDim,Complex.finrank_real_complex] at e
      omega

lemma bottom (A : Utower) (hr : 0 < r) :
    Module.Free ℤ (HZ (T A r) 0) ∧
    Function.Surjective ((homologyFunctor ℤ ℤ 0).map (pt (A.level r)).inclusion) := by
  obtain ⟨w,hu,ho⟩ := bottomCells A hr
  let := w
  let X := ↥(A.level r)
  let S := skeletalSpace X 1
  have sub : Subsingleton S := (P202.Homology.vertexEquiv X).symm.injective.subsingleton
  let F := homologyFunctor ℤ ℤ 0
  let i := skeletonToSpace X 1
  have hi : IsIso (F.map i) := ThomHomology.includeIso X 0 ho
  constructor
  · let e := (P202.SingularDegreeZero.totallyDisconnectedZero ℤ ℤ S).symm.trans
      (asIso (F.map i)).toLinearEquiv
    exact Module.Free.of_equiv e
  let j := (pt (A.level r)).inclusion
  let a : S ⟶ (pt (A.level r)).sub :=
    TopCat.ofHom ⟨fun _ => ⟨A.pt r,rfl⟩,continuous_const⟩
  have he : F.map (a ≫ j) = F.map i := by
    by_cases h : Nonempty S
    · let b : T A r ⟶ S := TopCat.ofHom ⟨fun _ => h.some,continuous_const⟩
      have inv (f : S ⟶ T A r) : F.map f ≫ F.map b = 𝟙 _ := by
        rw [← F.map_comp,show f ≫ b = 𝟙 _ by apply ConcreteCategory.hom_ext; intro x; exact sub.elim _ _,F.map_id]
      have hb : F.map b = CategoryTheory.inv (F.map i) := by
        apply (cancel_epi (F.map i)).mp
        rw [inv,IsIso.hom_inv_id]
      have : IsIso (F.map b) := by rw [hb]; infer_instance
      apply (cancel_mono (F.map b)).mp
      rw [inv,inv]
    · exact congrArg F.map (by ext x; exact (h ⟨x⟩).elim)
  intro x
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (F.map i)).mp inferInstance x
  refine ⟨F.map a z,?_⟩
  rw [F.map_comp] at he
  exact (ConcreteCategory.congr_hom he z).trans hz

lemma reduced_zero (p : ℕ) (A : Utower) (hr : 0 < r) :
    Subsingleton (H (A.level r) (ZMod p) 0) := by
  have hz (x : H (A.level r) (ZMod p) 0) : x = 0 := by
    apply point_back_inj p 0
    rw [map_zero]
    apply ((P202.UniversalCoefficientsCohomology.topological_zero ℤ (ZMod p)).1 (T A r)).1
    rw [map_zero]
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := (bottom A hr).2 z
    let P := pt (A.level r)
    let i := inclusion sing P
    let π := projection sing P
    have hn := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ (ZMod p) (ZMod p)
      π (LinearMap.id : ZMod p →ₗ[ℤ] ZMod p) 0 x (homologyMap i 0 y)
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at hn
    have hc : homologyMap i 0 ≫ homologyMap π 0 = 0 := by
      rw [← homologyMap_comp,show i ≫ π = 0 from cokernel.condition i,homologyMap_zero]
    have he : homologyMap π 0 (homologyMap i 0 y) = 0 := ConcreteCategory.congr_hom hc y
    refine hn.trans ?_
    rw [he,map_zero,map_zero]
    rfl
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma level_free (t : ThomHomologySpec.Tables A) (hr : 0 < r) (n : ℕ) :
    Module.Free ℤ (HZ (T A r) n) := by
  obtain ⟨odd,gap,_⟩ := ThomHomology.cellConsequences A r hr t
  by_cases hn : n = 0
  · subst n; exact (bottom A hr).1
  by_cases ho : n = 2*(n/2)+1
  · rw [ho]
    have := odd (n/2)
    exact Module.Free.of_subsingleton _ _
  by_cases hg : n/2 < r
  · have := gap (n/2) (by omega) hg
    rw [show n = 2*(n/2) by omega]
    exact Module.Free.of_subsingleton _ _
  rw [show n = td r (n/2-r) by unfold td ThomHomologySpec.deg; omega]
  exact Module.Free.of_basis (t r _ hr)

lemma level_inj (p : ℕ) (t : ThomHomologySpec.Tables A) (hr : 0 < r)
    (n : ℕ) (hn : 0 < n) (u v : H (A.level r) (ZMod p) n)
    (h : ∀ z : HZ (T A r) n, lineEval u z = lineEval v z) : u = v := by
  cases n with
  | zero => omega
  | succ n =>
    have := level_free t hr n
    apply point_back_inj p (n+1)
    apply ThomShufflePairing.eval_inj p n (A.level r)
    exact LinearMap.ext h

lemma level_gap (p : ℕ) (t : ThomHomologySpec.Tables A) (hr : 0 < r)
    (n : ℕ) (hn : ∀ i, n ≠ td r i) : Subsingleton (H (A.level r) (ZMod p) n) := by
  by_cases hz : n = 0
  · subst n; exact reduced_zero p A hr
  obtain ⟨odd,gap,_⟩ := ThomHomology.cellConsequences A r hr t
  have hs : Subsingleton (HZ (T A r) n) := by
    by_cases ho : n = 2*(n/2)+1
    · rw [ho]; exact odd _
    have e := hn (n/2-r)
    unfold td ThomHomologySpec.deg at e
    rw [show n = 2*(n/2) by omega]
    exact gap _ (by omega) (by omega)
  constructor
  intro x y
  apply level_inj p t hr n (by omega)
  intro z
  rw [hs.elim z 0]
  simp only [lineEval,map_zero]

lemma level_finite (hp : p.Prime) (t : ThomHomologySpec.Tables A) (hr : 0 < r)
    (n : ℕ) : Finite (H (A.level r) (ZMod p) n) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  by_cases h : ∃ i, n = td r i
  · obtain ⟨i,rfl⟩ := h
    let f := fun (u : H (A.level r) (ZMod p) (td r i)) (m : ThomHomologySpec.Mono r i) =>
      lineEval u (t r i hr m)
    apply Finite.of_injective f
    intro x y e
    apply level_inj p t hr _ (by unfold td ThomHomologySpec.deg; omega)
    have H := (t r i hr).ext (f₁ := evaluation ℤ (ZMod p) (sing.obj (T A r)) (td r i)
      (BocksteinSpec.back (projection sing (pt (A.level r))) (ZMod p) _ x))
      (f₂ := evaluation ℤ (ZMod p) (sing.obj (T A r)) (td r i)
      (BocksteinSpec.back (projection sing (pt (A.level r))) (ZMod p) _ y))
      (fun j => congrFun e j)
    exact fun z => DFunLike.congr_fun H z
  have := level_gap p t hr n (not_exists.mp h)
  infer_instance
end Low

def blockMap {A : Utower} (R : ThomRingSpec.Ring A) (r s : ℕ) :
    BasedMap (smash (A.level r) (A.level s)) (A.level (r+s)) :=
  Convolution.smashDesc (R.mul r s) (R.cont r s) (R.left r s) (R.right r s)

lemma level_expansion [Fact p.Prime] {A : Utower} (t : ThomHomologySpec.Tables A)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (Q : ∀ n, H (smash (A.level r) (A.level s)) (ZMod p) n → Prop)
    (zero : ∀ n, Q n 0) (add : ∀ n x y, Q n x → Q n y → Q n (x+y))
    (ext : ∀ i j (x : Inputs p A r i) (y : Inputs p A s j),
      Q (td r i + td s j) (exteriorZ (levelCells A r) (levelCells A s) x y))
    (n : ℕ) (v : H (smash (A.level r) (A.level s)) (ZMod p) n) : Q n v := by
  refine exterior_induction (levelCells A r) (levelCells A s)
    (level_finite (Fact.out : p.Prime) t hs) Q zero add ?_ n v
  intro i j x y
  by_cases h : (∃ k, i = td r k) ∧ (∃ l, j = td s l)
  · obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩ := h
    exact ext k l x y
  suffices he : exteriorZ (levelCells A r) (levelCells A s) x y = 0 by
    rw [he]; exact zero _
  apply restrict_injective (levelCells A r) (levelCells A s) _ _
  rw [map_zero,restrictCup _ _ (OddPower.cups_spec p _)]
  rcases not_and_or.mp h with h|h
  · rw [(level_gap p t hr i (not_exists.mp h)).elim x 0,map_zero,map_zero]
    rfl
  · rw [(level_gap p t hs j (not_exists.mp h)).elim y 0,map_zero,map_zero]


/-- The smash-product induction required by the Cartan comparison follows from
the reduced Künneth isomorphism and the Thom degree bounds on both factors. -/
lemma block_expansion (hp : p.Prime) {A : Utower} (t : ThomHomologySpec.Tables A)
    {r : ℕ} (hr : 0 < r) : ThomBlockCartanSpec.Expansion p A r := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold ThomBlockCartanSpec.Expansion
  dsimp only
  intro Q zero add ext
  apply level_expansion t hr (by decide : 0 < 1) Q zero add
  intro i j x y
  exact ext i j x y _ (exteriorZ_spec (levelCells A r) (levelCells A 1) x y)

lemma step_of_cartan {a : ∀ X : Pair.{0}, Letters p X} (cart : CartanPairing a)
    (gr : graded) : BlockStep a := by
  intro N L test hp gen reg ht A R c t d ι hf hb hc hw bl redT hs
    r hr k l m n z hz prod left right j w hv hd
  obtain ⟨F,total,terms⟩ := cart A R c hf hb hc hw t redT r hr
    (levelCells A r) (levelCells A 1) (level_free t hr) (level_free t (by decide : 0 < 1))
    (blockMap R r 1) (fun _ _ => rfl) (block_expansion hp t hr) k l _ _ _ prod j w hv hd
  rw [hz,mono_add]
  suffices each : ∀ u b, (p = 2 → 0 ∉ u) → (p = 2 → 0 ∉ b) →
      weight p u + weight p b = weight p w →
      ∃ y : ThomHomologySpec.B A (r+1) j,
        evaluate L test u (mono p m.val) * evaluate L test b (mono p n.val) =
          splitHom p (ι _ j (Nat.succ_pos r) (red p A _ j y)).val ∧
        ∀ x, F u b x = lineEval x y by
    obtain ⟨y,hy,he⟩ := combine_lifts ι (Nat.succ_pos r) j hp ht reg _ _ w hv F each
    exact ⟨y,hy,fun v => (total v).trans (he v)⟩
  intro u b hu hb e
  obtain ⟨van,pair⟩ := terms u b hu hb e
  by_cases h : Fits p r k u ∧ Fits p 1 l b
  · obtain ⟨⟨i,hi⟩,⟨o,ho⟩⟩ := h
    have sum : i+o = j := by
      unfold td at hi ho
      unfold degree ThomHomologySpec.deg at hi ho hd
      omega
    subst j
    obtain ⟨X,hX,px⟩ := left i u hu hi
    obtain ⟨Y,hY,py⟩ := right o b hb ho
    obtain ⟨Z,hZ,eq⟩ := chart_product hs hr (by decide : 0 < 1) X Y
    exact ⟨Z,by rw [hX,hY,eq,map_mul],pair i o hi ho rfl X Y Z (fun _ => px) (fun _ => py) hZ⟩
  have fail := not_and_or.mp h
  refine ⟨0,?_,fun x => (van fail x).trans (by simp only [lineEval,map_zero])⟩
  simp only [map_zero,Submodule.coe_zero]
  rcases fail with h|h
  · rw [evaluate_zero gr reg ht u m (fun i hi => h ⟨i,hi⟩),zero_mul]
  · rw [evaluate_zero gr reg ht b n (fun i hi => h ⟨i,hi⟩),mul_zero]

/-- Identify the stabilized Thom coaction for the realized square and odd-primary
operations, with the regular polynomial factor in split coordinates. -/
theorem decomposition : ThomStableCoactionSpec.decomposition := by
  obtain ⟨sq,odd⟩ := ThomBlockCartan.cartan
  exact decomposition_of_steps (fun S => step_of_cartan (sq S))
    (fun p hp ho h P B hP hB => step_of_cartan (odd p hp ho h P B hP hB))

end IndexGeometry.TOP05.ThomStableCoaction

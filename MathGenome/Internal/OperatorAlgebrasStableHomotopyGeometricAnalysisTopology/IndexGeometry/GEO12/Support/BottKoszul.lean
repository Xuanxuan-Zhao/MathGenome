import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottKoszul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_8

noncomputable section
namespace IndexGeometry.GEO12.BottKoszul
open Vertical TOP05 TOP05.KoszulSpec
variable {r : ℕ}

open scoped InnerProductSpace
lemma sumCoord {ι : Type} (t : Finset ι) (a : ι → Fiber r) (s : Finset (Fin r)) :
    (∑ i ∈ t, a i) s = ∑ i ∈ t, a i s := map_sum (EuclideanSpace.proj s) a t
lemma iota_val (j : Fin r) (a : Fiber r) (s : Finset (Fin r)) :
    iota j a s = if j ∈ s then 0 else sign j s * a (insert j s) := by
  simp only [iota, _root_.sum_apply, sumCoord]
  rw [Finset.sum_eq_single (insert j s)]
  · by_cases h : j ∈ s
    · simp [h, Finset.erase_ne_self.mpr h]
    · simp [h, sign, Finset.filter_insert, mul_comm]
  · intro t _ ht
    split
    next h =>
      have ne : t.erase j ≠ s := fun he => ht (by rw [← he, Finset.insert_erase h])
      simp [Ne.symm ne]
    · simp
  · simp

lemma eps_val (j : Fin r) (a : Fiber r) (s : Finset (Fin r)) :
    epsilon j a s = if j ∈ s then sign j (s.erase j) * a (s.erase j) else 0 := by
  simp only [epsilon, _root_.sum_apply, sumCoord]
  rw [Finset.sum_eq_single (s.erase j)]
  · by_cases h : j ∈ s
    · simp [h, mul_comm]
    · simp [h]
  · intro t _ ht
    split
    · simp
    next h =>
      have ne : insert j t ≠ s := fun he => ht (by rw [← he, Finset.erase_insert h])
      simp [Ne.symm ne]
  · simp

lemma grade_val (a : Fiber r) (s : Finset (Fin r)) :
    grading r a s = (-1 : ℂ)^s.card * a s := by
  simp [grading, _root_.sum_apply, sumCoord, PiLp.single_apply,mul_comm]

lemma iota_single (j : Fin r) (s : Finset (Fin r)) :
    iota j (EuclideanSpace.single s 1) = if j ∈ s then
      EuclideanSpace.single (s.erase j) (sign j s) else 0 := by
  simp only [iota,_root_.sum_apply]
  rw [Finset.sum_eq_single s]
  · split <;> simp
  · intro t _ ht
    split <;> simp [ht]
  · simp

lemma adj (j : Fin r) : ContinuousLinearMap.adjoint (iota j) = epsilon j := by
  ext a s
  have h := ContinuousLinearMap.adjoint_inner_right (iota j) (EuclideanSpace.single s 1) a
  rw [iota_single] at h
  by_cases hs : j ∈ s
  · have he : (s.erase j).filter (· < j) = s.filter (· < j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun p => ⟨p.1.2,p.2⟩,fun p => ⟨⟨ne_of_lt p.2,p.1⟩,p.2⟩⟩
    simpa [hs, eps_val, EuclideanSpace.inner_single_left,sign,he] using h
  · simpa [hs, eps_val, EuclideanSpace.inner_single_left] using h

lemma adj_sum (x : Space r) : ContinuousLinearMap.adjoint (interior x) =
    ∑ j, star (x j) • epsilon j := by
  unfold interior
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smulₛₗ, adj]
  rfl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin r) ℝ V)
lemma formula (v η : V) :
    bott e v η = interior (z e v η) + ContinuousLinearMap.adjoint (interior (z e v η)) := by
  rw [adj_sum,interior,bott,Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [z,c,cHat,WithLp.ofLp_toLp,star_sub,star_mul',Complex.star_def,Complex.conj_ofReal,Complex.conj_I,neg_mul,sub_neg_eq_add,smul_sub,smul_add]
  change _ = ((e.repr v j : ℂ) - Complex.I * (e.repr η j : ℂ)) • iota j +
    ((e.repr v j : ℂ) + Complex.I * (e.repr η j : ℂ)) • epsilon j
  rw [sub_smul (e.repr v j : ℂ) (Complex.I * (e.repr η j : ℂ)) (iota j),
    add_smul (e.repr v j : ℂ) (Complex.I * (e.repr η j : ℂ)) (epsilon j),
    mul_smul Complex.I (e.repr η j : ℂ) (iota j), mul_smul Complex.I (e.repr η j : ℂ) (epsilon j)]
  abel

abbrev unitVec (j : Fin r) : Space r := EuclideanSpace.single j 1
def takeOne (j : Fin r) : Module.End ℂ (Forms (Space r)) where
  toFun a := contract (unitVec j) a
  map_add' := by intros; funext k; simp [contract]
  map_smul' := by intros; funext k; simp [contract]

def sampleList : List (Fin r) → Forms (Space r) →ₗ[ℂ] ℂ
  | [] => { toFun := fun a => a 0 Fin.elim0
            map_add' := by intros; rfl
            map_smul' := by intros; rfl }
  | j :: l => (sampleList l).comp (takeOne j)

def coeff (s : Finset (Fin r)) := sampleList (s.sort (· ≤ ·))

lemma step {i : Fin r} {s : Finset (Fin r)} (h : ∀ x ∈ s, i < x) (a : Forms (Space r)) :
    coeff (insert i s) a = coeff s (contract (unitVec i) a) := by
  unfold coeff
  rw [Finset.sort_insert _ (fun x hx => (h x hx).le) (fun hi => lt_irrefl _ (h i hi))]
  rfl

lemma sign_low {i : Fin r} {s : Finset (Fin r)} (h : ∀ x ∈ s, i < x) :
    sign i s = 1 := by
  have h0 : s.filter (· < i) = ∅ := Finset.filter_eq_empty_iff.mpr
    fun x hx => not_lt_of_ge (h x hx).le
  simp [sign,h0]

lemma sign_up {i j : Fin r} {s : Finset (Fin r)} (hi : i ∉ s) (hij : i < j) :
    sign j (insert i s) = -sign j s := by
  simp [sign,Finset.filter_insert,hij,Finset.card_insert_of_notMem,hi,pow_succ]

lemma swapC (u v : Space r) (a : Forms (Space r)) :
    contract u (contract v a) = -contract v (contract u a) := by
  have h (x : Space r) : contract x (contract x a) = 0 :=
    funext fun n => AlternatingMap.curryLeft_same (a (n+2)) x
  have q := h (u+v)
  have hadd (x y : Space r) (b : Forms (Space r)) :
      contract (x+y) b = contract x b + contract y b := by funext k; simp [contract]
  have hadd' (x : Space r) (b c : Forms (Space r)) :
      contract x (b+c) = contract x b + contract x c := by funext k; simp [contract]
  rw [hadd,hadd,hadd',hadd',h,h,zero_add,add_zero] at q
  exact eq_neg_of_add_eq_zero_left q

def readForms (r : ℕ) : Forms (Space r) →ₗ[ℂ] Fiber r where
  toFun a := WithLp.toLp 2 fun s => coeff s a
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma coeffC (j : Fin r) (s : Finset (Fin r)) (a : Forms (Space r)) :
    coeff s (contract (unitVec j) a) =
      if j ∈ s then 0 else sign j s * coeff (insert j s) a := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    rw [step (by simp : ∀ x ∈ (∅ : Finset (Fin r)), j < x)]
    simp [sign]
  | insert i s h ih =>
    have hi : i ∉ s := fun hi => lt_irrefl _ (h i hi)
    rcases lt_trichotomy i j with hij|rfl|hji
    · rw [step h,swapC,map_neg,ih]
      by_cases hj : j ∈ s
      · simp [hj]
      have hh : ∀ x ∈ insert j s, i < x := by simpa using And.intro hij h
      rw [sign_up hi hij,Finset.insert_comm j i,step hh]
      simp [hj,hij.ne']
    · rw [step h,show contract (unitVec i) (contract (unitVec i) a) = 0 from
        funext fun n => AlternatingMap.curryLeft_same (a (n+2)) _]
      simp
    · have hh : ∀ x ∈ insert i s, j < x := by
        simpa using And.intro hji (show ∀ x ∈ s, j < x from fun x hx => hji.trans (h x hx))
      rw [step hh,sign_low hh,ite_eq_right (fun hj => lt_irrefl _ (hh j hj)),one_mul]

lemma readC (x : Space r) (a : Forms (Space r)) :
    interior x (readForms r a) = readForms r (contract x a) := by
  have hx : ∑ j, x j • unitVec j = x := by
    ext i
    simp [unitVec, show ∀ (t : Finset (Fin r)) (f : Fin r → Space r),
      (∑ j ∈ t, f j) i = ∑ j ∈ t, f j i from fun t f => map_sum (EuclideanSpace.proj i) f t,
      PiLp.single_apply]
  change _ = readForms r (Koszul.contraction a x)
  conv_rhs => rw [← hx,map_sum,map_sum]
  unfold interior
  rw [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,_root_.smul_apply]
  congr 1
  ext s
  rw [iota_val]
  exact (coeffC j s a).symm

lemma coeffW (j : Fin r) (s : Finset (Fin r)) (a : Forms (Space r)) :
    coeff s (wedge (innerₛₗ ℂ (unitVec j)) a) =
      if j ∈ s then sign j (s.erase j) * coeff (s.erase j) a else 0 := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    rw [ite_eq_right (by simp)]
    unfold coeff
    rw [Finset.sort_empty]
    rfl
  | insert i s h ih =>
    have hi : i ∉ s := fun hi => lt_irrefl _ (h i hi)
    rw [step h,eq_sub_of_add_eq (Koszul.cartan _ _ _), map_sub,map_smul,ih]
    have hu : innerₛₗ ℂ (unitVec j) (unitVec i) = if j = i then 1 else 0 := by
      simp [unitVec,innerₛₗ_apply_apply,EuclideanSpace.inner_single_left, PiLp.single_apply]
    rw [hu]
    by_cases he : j = i
    · subst j
      simp [hi,sign_low h]
    rw [ite_eq_right he,zero_smul,zero_sub]
    by_cases hj : j ∈ s
    · have hh : ∀ x ∈ s.erase j, i < x := fun x hx => h x (Finset.mem_of_mem_erase hx)
      rw [Finset.erase_insert_of_ne (Ne.symm he), sign_up (fun hm => hi (Finset.mem_of_mem_erase hm))
        (h j hj), step hh]
      simp [hj]
    · simp [he,hj]

lemma readW (x : Space r) (a : Forms (Space r)) :
    ContinuousLinearMap.adjoint (interior x) (readForms r a) =
      readForms r (wedge (innerₛₗ ℂ x) a) := by
  let L : Module.Dual ℂ (Space r) →ₗ[ℂ] Forms (Space r) :=
    { toFun := fun l => wedge l a
      map_add' := by
        intro l k
        funext n
        cases n <;> ext <;> simp [wedge,AlternatingMap.alternatizeUncurryFin_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c l
        funext n
        cases n <;> ext <;> simp [wedge,AlternatingMap.alternatizeUncurryFin_apply,mul_assoc,Finset.mul_sum,mul_left_comm] }
  have hx : ∑ j, x j • unitVec j = x := by
    ext i
    simp [unitVec, show ∀ (t : Finset (Fin r)) (f : Fin r → Space r),
      (∑ j ∈ t, f j) i = ∑ j ∈ t, f j i from fun t f => map_sum (EuclideanSpace.proj i) f t,
      PiLp.single_apply]
  change _ = readForms r (L (innerₛₗ ℂ x))
  conv_rhs => rw [← hx,map_sum,map_sum,map_sum]
  rw [adj_sum,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smulₛₗ,map_smul,map_smul,_root_.smul_apply,starRingEnd_apply]
  congr 1
  ext s
  rw [eps_val]
  exact (coeffW j s a).symm

lemma readGrade (a : Forms (Space r)) :
    grading r (readForms r a) = readForms r (Koszul.sign a) := by
  ext s
  rw [grade_val]
  change (-1 : ℂ)^s.card * coeff s a = coeff s (Koszul.sign a)
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    simp [coeff,sampleList,Koszul.sign]
  | insert i s h ih =>
    rw [step h,step h,Koszul.contract_sign,map_neg,← ih,
      Finset.card_insert_of_notMem (fun hi => lt_irrefl _ (h i hi)),pow_succ]
    ring

lemma readInj : Function.Injective (readForms r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  funext n
  induction n generalizing a with
  | zero =>
    ext w
    rw [Subsingleton.elim w Fin.elim0]
    have h : coeff ∅ a = 0 := congrArg (fun b : Fiber r => b ∅) ha
    unfold coeff at h
    rw [Finset.sort_empty] at h
    exact h
  | succ n ih =>
    ext w
    have h := ih (contract (w 0) a) (by rw [← readC,ha,map_zero])
    have q := DFunLike.congr_fun h (Fin.tail w)
    change a (n+1) (Fin.cons (w 0) (Fin.tail w)) = 0 at q
    rwa [Fin.cons_self_tail] at q

def identify (r : ℕ) : Forms (Space r) ≃ₗ[ℂ] Fiber r := by
  letI : FiniteDimensional ℂ (Forms (Space r)) :=
    Module.finite_of_finrank_pos (by rw [Koszul.dimForms]; positivity)
  have hd : Module.finrank ℂ (Forms (Space r)) = Module.finrank ℂ (Fiber r) := by
    simp [Koszul.dimForms,Space,Fiber]
  exact LinearEquiv.ofBijective (readForms r)
    ⟨readInj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp readInj⟩

lemma matchSymbol (v η : V) (a : Forms (Space r)) :
    bott e v η (identify r a) =
      identify r (symbol (z e v η) (innerₛₗ ℂ (z e v η)) a) := by
  rw [formula,symbol,map_add]
  exact congrArg₂ (· + ·) (readC _ _) (readW _ _)

lemma zInner (v η w ξ : V) :
    ⟪z e v η, z e w ξ⟫_ℂ = (⟪v,w⟫_ℝ : ℂ) + ⟪η,ξ⟫_ℝ +
      Complex.I * ((⟪η,w⟫_ℝ : ℂ) - ⟪v,ξ⟫_ℝ) := by
  simp only [← e.repr.inner_map_map, PiLp.inner_apply,Complex.ofReal_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [z,RCLike.inner_apply]
  ring_nf
  simp [Complex.I_sq]

lemma extensionUnitary (g : V ≃ₗᵢ[ℝ] V) :
    ∃ U : Space r ≃ₗᵢ[ℂ] Space r, ∀ v η, U (z e v η) = z e (g v) (g η) := by
  let R (x : Space r) := e.repr.symm (WithLp.toLp 2 fun j => (x j).re)
  let J (x : Space r) := e.repr.symm (WithLp.toLp 2 fun j => -(x j).im)
  have rz (v η : V) : R (z e v η) = v := by
    apply e.repr.injective
    ext i
    simp [R,z]
  have jz (v η : V) : J (z e v η) = η := by
    apply e.repr.injective
    ext i
    simp [J,z]
  have restore (x : Space r) : z e (R x) (J x) = x := by
    ext i
    apply Complex.ext <;> simp [R,J,z]
  let f (x : Space r) := z e (g (R x)) (g (J x))
  have fz (v η : V) : f (z e v η) = z e (g v) (g η) := by simp only [f,rz,jz]
  have onto : Function.Surjective f := fun x =>
    ⟨z e (g.symm (R x)) (g.symm (J x)), by rw [fz,g.apply_symm_apply,g.apply_symm_apply,restore]⟩
  have ip (x y : Space r) : ⟪f x,f y⟫_ℂ = ⟪x,y⟫_ℂ := by
    conv_rhs => rw [← restore x,← restore y]
    simp only [f,zInner,g.inner_map_map]
  let L : Space r →ₗ[ℂ] Space r :=
    { toFun := f
      map_add' := by
        intro x y
        apply ext_inner_left ℂ
        intro w
        obtain ⟨t,rfl⟩ := onto w
        rw [inner_add_right,ip,ip,ip,inner_add_right]
      map_smul' := by
        intro c x
        apply ext_inner_left ℂ
        intro w
        obtain ⟨t,rfl⟩ := onto w
        simp only [RingHom.id_apply,inner_smul_right,ip] }
  exact ⟨(LinearEquiv.ofBijective L ⟨(L.isometryOfInner ip).injective,onto⟩).isometryOfInner ip,fz⟩

theorem comparisonResult : comparison := by
  intro r
  refine ⟨identify r,readGrade,readC,readW,?_⟩
  intro V _ _ e
  refine ⟨matchSymbol e,?_⟩
  intro g
  obtain ⟨U,hU⟩ := extensionUnitary e g
  refine ⟨U,hU,?_⟩
  intro v η a b hab n w
  rw [matchSymbol,matchSymbol,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,← hU]
  let x := z e v η
  have hc : contract (U x) b n (U ∘ w) = contract x a n w := by
    have hw : Matrix.vecCons (U x) (U ∘ w) = U ∘ Matrix.vecCons x w := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [contract,AlternatingMap.curryLeft_apply_apply,hw,hab]
  simp only [symbol,Pi.add_apply,_root_.add_apply]
  congr 1
  cases n with
  | zero => rfl
  | succ n =>
    simp only [wedge,AlternatingMap.alternatizeUncurryFin_apply,LinearMap.smulRight_apply,
      _root_.smul_apply,innerₛₗ_apply_apply,Function.comp_apply,U.inner_map_map]
    apply Finset.sum_congr rfl
    intro i _
    rw [show i.removeNth (U ∘ w) = U ∘ i.removeNth w from rfl, hab]

lemma oddSymbol (v η : V) (a : Fiber r) :
    grading r (bott e v η a) = -(bott e v η (grading r a)) := by
  obtain ⟨b,rfl⟩ := (identify r).surjective a
  have hg (c : Forms (Space r)) : grading r (identify r c) = identify r (Koszul.sign c) :=
    readGrade c
  rw [matchSymbol,hg,hg,matchSymbol,Koszul.anti,map_neg]

lemma square (v η : V) (a : Fiber r) :
    bott e v η (bott e v η a) = ((‖v‖^2 + ‖η‖^2 : ℝ) : ℂ) • a := by
  obtain ⟨b,rfl⟩ := (identify r).surjective a
  rw [matchSymbol,matchSymbol,Koszul.symbol_sq,map_smul,innerₛₗ_apply_apply,zInner,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm η v]
  simp

theorem normalResult : normal := by
  intro r V _ _ e v η
  refine ⟨formula e v η,oddSymbol e v η,square e v η,?_⟩
  intro hn
  let t := ((‖v‖^2 + ‖η‖^2 : ℝ) : ℂ)
  have ht : t ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    rcases hn with hv|hη <;> positivity
  constructor
  · intro a ha
    change grading r a = a at ha
    change grading r _ = -_
    rw [oddSymbol,ha]
  constructor
  · intro a _ b _ hab
    have q := congrArg (bott e v η) hab
    rw [square,square] at q
    exact smul_right_injective _ ht q
  · intro b hb
    change grading r b = -b at hb
    refine ⟨t⁻¹ • bott e v η b,?_,?_⟩
    · change grading r _ = _
      rw [map_smul,oddSymbol,hb,map_neg,neg_neg]
    · rw [map_smul,square,inv_smul_smul₀ ht]

lemma line (e : OrthonormalBasis (Fin 1) ℝ V) (v η : V) :
    bott e v η (EuclideanSpace.single ∅ 1) =
      EuclideanSpace.single {0} (star (z e v η 0)) := by
  rw [formula,adj_sum,interior,Fin.sum_univ_one,Fin.sum_univ_one,
    _root_.add_apply,_root_.smul_apply,_root_.smul_apply,iota_single]
  have he : epsilon (0 : Fin 1) (EuclideanSpace.single ∅ 1) =
      EuclideanSpace.single {0} 1 := by
    simp only [epsilon,_root_.sum_apply]
    rw [Finset.sum_eq_single ∅]
    · simp [sign]
    · intro s _ hs
      split <;> simp [hs]
    · simp
  rw [he]
  ext s
  simp [PiLp.single_apply]

theorem factorsResult : factors := by
  refine ⟨line,fun r => KoszulClass.powerAll r ?_,KoszulClass.clutchResult,Koszul.bundle⟩
  simp [Space]

open scoped TensorProduct

lemma total_match (x : Space r) (a : Forms (Space r)) :
    total x (identify r a) = identify r (symbol x (innerₛₗ ℂ x) a) := by
  rw [symbol,map_add]
  exact congrArg₂ (· + ·) (readC _ _) (readW _ _)

theorem directSumResult : directSum := by
  intro m n t s hs
  let o := EuclideanSpace.basisFun (Fin t) ℂ
  let resolution : Koszul.Resolution (Space t) :=
    ⟨_,o,fun i => innerₛₗ ℂ (o i),o.sum_repr'⟩
  have onto := Koszul.prod_onto s resolution
  let fin (k : ℕ) : FiniteDimensional ℂ (Forms (Space k)) :=
    Module.finite_of_finrank_pos (by rw [Koszul.dimForms]; positivity)
  have hd : Module.finrank ℂ (Forms (Space m) ⊗[ℂ] Forms (Space n)) =
      Module.finrank ℂ (Forms (Space t)) := by
    rw [Module.finrank_tensorProduct,Koszul.dimForms,Koszul.dimForms,Koszul.dimForms,
      ← s.finrank_eq,Module.finrank_prod,pow_add]
  let P := LinearEquiv.ofBijective (Koszul.prodTensor s)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr onto,onto⟩
  let T := (TensorProduct.congr (identify m).symm (identify n).symm).trans
    (P.trans (identify t))
  have ht (a : Forms (Space m)) (b : Forms (Space n)) :
      T (identify m a ⊗ₜ[ℂ] identify n b) = identify t (Koszul.prodForm s a b) := by
    simp only [T,LinearEquiv.trans_apply,TensorProduct.congr_tmul,LinearEquiv.symm_apply_apply]
    rfl
  have hg {k} (a : Forms (Space k)) :
      grading k (identify k a) = identify k (Koszul.sign a) := readGrade a
  refine ⟨T,?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := (identify m).surjective a
  obtain ⟨b,rfl⟩ := (identify n).surjective b
  constructor
  · rw [ht,hg,hg,hg,ht,Koszul.prod_sign]
  intro x y
  have hl (w : Space t) : innerₛₗ ℂ (s (x,y)) w =
      innerₛₗ ℂ x (s.symm w).1 + innerₛₗ ℂ y (s.symm w).2 := by
    obtain ⟨v,rfl⟩ := s.surjective w
    rw [s.symm_apply_apply]
    exact hs (x,y) v
  rw [ht,total_match,total_match,total_match,hg,ht,ht,
    Koszul.prod_symbol s a b _ _ _ _ hl,s.symm_apply_apply,map_add]

end IndexGeometry.GEO12.BottKoszul

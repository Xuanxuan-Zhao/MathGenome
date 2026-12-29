import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.OrdinarySheets
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_FINITE

noncomputable section
open Polynomial Filter Topology Metric
namespace FourVolumes.AN05.Sheets
variable {n d : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d}

section
variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable (f : A →+* R) (x : R) (δ : A)

/-- Elements representable as a polynomial in x after multiplication by a power of δ. -/
def fractions : Subring R where
  carrier := {u | ∃ k : ℕ, ∃ p : A[X], f δ ^ k * u = p.eval₂ f x}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨0,1,by simp⟩
  neg_mem' := by
    rintro _ ⟨k,p,h⟩
    exact ⟨k,-p,by rw [eval₂_neg,← h,mul_neg]⟩
  add_mem' := by
    rintro u v ⟨k,p,h⟩ ⟨l,q,e⟩
    refine ⟨k+l,C δ ^ l * p + C δ ^ k * q,?_⟩
    rw [eval₂_add,eval₂_mul,eval₂_mul,eval₂_pow,eval₂_pow,eval₂_C,← h,← e,pow_add]
    ring
  mul_mem' := by
    rintro u v ⟨k,p,h⟩ ⟨l,q,e⟩
    exact ⟨k+l,p*q,by rw [eval₂_mul,← h,← e,pow_add]; ring⟩

lemma base_mem (a : A) : f a ∈ fractions f x δ :=
  ⟨0,C a,by simp⟩

lemma poly_mem (T : Subring R) (h : ∀ a, f a ∈ T) (hx : x ∈ T) (p : A[X]) :
    p.eval₂ f x ∈ T := by
  rw [eval₂_eq_sum_range]
  exact T.sum_mem fun i _ => T.mul_mem (h _) (T.pow_mem hx _)

end

variable (a : ProjectionData b)

lemma annihilate [P.IsPrime] (x : ProjectionR P) (W : (Rn d)[X])
    (h : ProjectionMinimal a.inclusion x W) :
    W.eval₂ (projectionInclusion b) x = 0 ∧
      ∀ p : (Rn d)[X], p.eval₂ (projectionInclusion b) x = 0 → W ∣ p := by
  let j := algebraMap (Rn d) (ProjectionK d)
  let r := algebraMap (ProjectionR P) (ProjectionL P)
  have e (p : (Rn d)[X]) :
      r (p.eval₂ (projectionInclusion b) x) = (p.map j).eval₂ a.inclusion (r x) := by
    rw [eval₂_map,hom_eval₂]
    exact congrArg (fun f => p.eval₂ f (r x)) (RingHom.ext fun z => (a.extendsBase z).symm)
  constructor
  · apply IsFractionRing.injective (ProjectionR P) (ProjectionL P)
    exact (e W).trans (h.2.1.trans (map_zero r).symm)
  intro p hp
  have dv := h.2.2 (p.map j) (by rw [← e,hp,map_zero])
  exact (Polynomial.map_dvd_map j (IsFractionRing.injective _ _) h.1).mp dv

def front {m : ℕ} (h : d ≤ m) (x : Cn m) : Cn d := fun i => x (Fin.castLE h i)

def restrictRing {m : ℕ} (u : Cn m → Cn d) (hu : Differentiable ℂ u) (he : u 0 = 0) :
    Rn d →+* Rn m :=
  let t : Tendsto u (𝓝 0) (𝓝 0) := by simpa [he] using hu.continuous.tendsto 0
  { toFun := fun g => ⟨g.val.compTendsto u t, by
      obtain ⟨f,⟨U,o,h,H⟩,e⟩ := g.property
      rw [← e]
      exact ⟨f ∘ u,⟨u ⁻¹' U,o.preimage hu.continuous,by simpa [he] using h,
        (holomorphicIff (o.preimage hu.continuous)).mpr
          ((powerDifferentiable H).comp hu.differentiableOn (fun _ h => h))⟩,rfl⟩⟩
    map_zero' := Subtype.ext rfl
    map_one' := Subtype.ext rfl
    map_add' := by rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩; exact Subtype.ext rfl
    map_mul' := by rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩; exact Subtype.ext rfl }

def extendRing {m : ℕ} (h : d ≤ m) := restrictRing (front h) (by unfold front; fun_prop) rfl

lemma extend_val {m : ℕ} (h : d ≤ m) (f : Rn d) :
    germValue 0 (extendRing h f) = germValue 0 f := by
  rcases f with ⟨_,f,_,rfl⟩
  rfl

lemma extend_step {m : ℕ} (h : d ≤ m) :
    (adjoinLast m).comp (extendRing h) = extendRing (Nat.le.step h) := by
  apply RingHom.ext
  rintro ⟨_,f,_,rfl⟩
  exact Subtype.ext rfl

/-- Induct down the coordinate tower. Division removes the last variable modulo its
monic equation, leaving coefficients in the image of the preceding ring. -/
lemma divide_all {R : Type} [CommRing R] (T : Subring R) (h : d ≤ n)
    (u : Rn n →+* R)
    (hb : ∀ f, u (extendRing h f) ∈ T)
    (hw : ∀ i : Trans n d, u (coordinateGerm i.val) ∈ T ∧
      ∃ W : (Rn d)[X], W.Monic ∧ 0 < W.natDegree ∧
      W.map (germValue 0) = X ^ W.natDegree ∧
      W.eval₂ (u.comp (extendRing h)) (u (coordinateGerm i.val)) = 0)
    (f : Rn n) : u f ∈ T := by
  induction n, h using Nat.le_induction with
  | base =>
    have e : extendRing (le_refl d) f = f := by
      rcases f with ⟨_,f,_,rfl⟩
      exact Subtype.ext rfl
    exact e ▸ hb f
  | succ m h ih =>
    let v := u.comp (adjoinLast m)
    have e : v.comp (extendRing h) = u.comp (extendRing (Nat.le.step h)) := by
      rw [show v = u.comp (adjoinLast m) from rfl, RingHom.comp_assoc,extend_step]
    have ih' : ∀ g, v g ∈ T := by
      apply ih v
      · intro g
        change v.comp (extendRing h) g ∈ T
        rw [e]; exact hb g
      intro i
      rw [e]
      exact hw ⟨i.val.castSucc,i.property⟩
    obtain ⟨hz,W,hm,hp,hs,he⟩ := hw ⟨Fin.last m,h⟩
    let L := W.map (extendRing h)
    have hd : Distinguished L W.natDegree := by
      refine ⟨hm.map _,hm.natDegree_map _,fun j hj => ?_⟩
      have H := congrArg (fun p : ℂ[X] => p.coeff j) hs
      simpa [L,coeff_map,extend_val,coeff_X_pow,hj.ne] using H
    obtain ⟨⟨q,p⟩,⟨_,eq⟩,_⟩ := weierstrassDivision L f hp hd
    have zero : u (evalLast m L) = 0 := by
      change u (eval₂ _ _ (W.map _)) = 0
      rw [hom_eval₂,eval₂_map]
      rw [← e] at he
      exact he
    rw [eq,map_add,map_mul,zero,zero_mul,zero_add]
    change u (eval₂ _ _ p) ∈ T
    rw [hom_eval₂]
    exact poly_mem v _ T ih' hz p

lemma wpos (i : Fin n) : 0 < (a.W i).natDegree := by
  let := b.prime
  have h := (annihilate a _ _ (a.minimalW i)).1
  by_contra! e
  rw [eq_one_of_monic_natDegree_zero (a.minimalW i).1 (Nat.eq_zero_of_le_zero e),
    eval₂_one] at h
  exact one_ne_zero h

lemma divide_coords {R : Type} [CommRing R] (T : Subring R) (u : Rn n →+* R)
    (hb : ∀ f, u (b.pull f) ∈ T)
    (hw : ∀ i : Trans n d, u (b.z i.val) ∈ T ∧
      (a.W i.val).eval₂ (u.comp b.pull) (u (b.z i.val)) = 0)
    (f : Rn n) : u f ∈ T := by
  let e := b.coords.toContinuousLinearEquiv
  let v := restrictRing e e.differentiable (map_zero e)
  let w := restrictRing e.symm e.symm.differentiable (map_zero _)
  have h : v.comp (extendRing b.le) = b.pull := by
    apply RingHom.ext
    rintro ⟨_,g,_,rfl⟩
    exact Subtype.ext (b.pull_eq _ g rfl).symm
  have hz (i) : v (coordinateGerm i) = b.z i := Subtype.ext (b.z_eq i).symm
  have eq : v (w f) = f := by
    rcases f with ⟨_,g,_,rfl⟩
    apply Subtype.ext
    exact Germ.coe_eq.mpr (show (g ∘ e.symm) ∘ e =ᶠ[𝓝 0] g by simp [Function.comp_def])
  rw [← eq]
  apply divide_all T b.le (u.comp v) _ _ (w f)
  · intro g
    change u (v.comp (extendRing b.le) g) ∈ T
    rw [h]; exact hb g
  intro i
  rw [RingHom.comp_assoc,h,RingHom.comp_apply,hz]
  exact ⟨(hw i).1,_,(a.minimalW i.val).1,wpos a _,a.specialW _,(hw i).2⟩

section
variable {S : Type} [CommRing S] (s : Rn d →+* S) (y : S)
def paired := (projectionInclusion b).prod s

lemma projections (x : ProjectionR P) (p : (Rn d)[X]) :
    p.eval₂ (paired (b := b) s) (x,y) =
      (p.eval₂ (projectionInclusion b) x, p.eval₂ s y) := by
  apply Prod.ext
  · exact (hom_eval₂ p (paired (b := b) s) (RingHom.fst (ProjectionR P) S) (x,y))
  · exact (hom_eval₂ p (paired (b := b) s) (RingHom.snd (ProjectionR P) S) (x,y))

/-- The first component is the quotient class and the second is the proposed
evaluation. Both must have the same numerator and denominator. -/
def pairs := fractions (paired (b := b) s) (a.theta,y) (projectionDelta a.Q)

/-- Minimality gives divisibility by Q over the base ring. In the second component
Q vanishes and the denominator can be cancelled. -/
lemma transfer (hδ : IsUnit (s (projectionDelta a.Q))) (hy : a.Q.eval₂ s y = 0)
    (z : ProjectionR P × S) (hz : z ∈ pairs a s y) (e : z.1 = 0) : z.2 = 0 := by
  let := b.prime
  obtain ⟨k,p,hp⟩ := hz
  rw [projections] at hp
  have h : (projectionInclusion b (projectionDelta a.Q)) ^ k * z.1 =
      p.eval₂ (projectionInclusion b) a.theta := congrArg Prod.fst hp
  rw [e,mul_zero] at h
  obtain ⟨r,hr⟩ := (annihilate a _ _ a.minimal).2 _ h.symm
  have g : s (projectionDelta a.Q) ^ k * z.2 = p.eval₂ s y := congrArg Prod.snd hp
  rw [hr,eval₂_mul,hy,zero_mul] at g
  exact (hδ.pow k).mul_right_eq_zero.mp g

def subst (i : Trans n d) (v : S) : S := v * (a.B i).eval₂ s y

lemma coord_pair (v : S) (hv : s (projectionDelta a.Q) * v = 1) (i : Trans n d) :
    (projectionCoordinate b i.val, subst a s y i v) ∈ pairs a s y := by
  refine ⟨1,a.B i,?_⟩
  rw [projections,pow_one]
  exact Prod.ext (a.relation i) (show s _ * (v * _) = _ by rw [← mul_assoc,hv,one_mul])

lemma w_subst (v : S) (hv : s (projectionDelta a.Q) * v = 1)
    (hy : a.Q.eval₂ s y = 0) (i : Trans n d) :
    (a.W i.val).eval₂ s (subst a s y i v) = 0 := by
  let := b.prime
  have h := poly_mem _ _ (pairs a s y) (base_mem _ _ _) (coord_pair a s y v hv i) (a.W i.val)
  rw [projections] at h
  exact transfer a s y (isUnit_iff_exists_inv.mpr ⟨_,hv⟩) hy _ h
    (annihilate a _ _ (a.minimalW i.val)).1
end

lemma rep_eq (f : Rn d) : (rep f : Germ (𝓝 (0 : Cn d)) ℂ) = f.val :=
  f.property.choose_spec.2

lemma rep_zero (f : Rn d) : rep f 0 = germValue 0 f :=
  congrArg Germ.valueRingHom (rep_eq f)

lemma rep_diff (f : Rn d) : ∀ᶠ z in 𝓝 (0 : Cn d), DifferentiableAt ℂ (rep f) z := by
  obtain ⟨U,o,h,H⟩ := f.property.choose_spec.1
  exact (o.eventually_mem h).mono fun z hz =>
    (powerDifferentiable H).differentiableAt (o.mem_nhds hz)

/-- A polynomial over the function ring allows specialization of finite polynomial
identities, in particular the resultant identity, without evaluating arbitrary germs. -/
def expand (p : (Rn d)[X]) : (Cn d → ℂ)[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), C (rep (p.coeff j)) * X ^ j

lemma expand_at (p : (Rn d)[X]) (z : Cn d) :
    (expand p).map (Pi.evalRingHom _ z) = family p z := by
  simp [expand,family,Polynomial.map_sum]

lemma expand_germ (p : (Rn d)[X]) :
    (expand p).map (Germ.coeRingHom (𝓝 0)) = p.map (germRing 0).subtype := by
  unfold expand
  rw [Polynomial.map_sum]
  conv_rhs => rhs; rw [as_sum_range_C_mul_X_pow p]
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.map_mul, map_C,Polynomial.map_pow,map_X]
  rw [show Germ.coeRingHom (𝓝 0) (rep (p.coeff i)) = (germRing 0).subtype (p.coeff i)
    from rep_eq _]

lemma family_zero (p : (Rn d)[X]) : family p 0 = p.map (germValue 0) := by
  conv_rhs => rhs; rw [as_sum_range_C_mul_X_pow p]
  simp [family,Polynomial.map_sum,rep_zero]

lemma family_coeff (p : (Rn d)[X]) (z : Cn d) (j : ℕ) :
    (family p z).coeff j = if j < p.natDegree+1 then rep (p.coeff j) z else 0 := by
  simp [family,finsetSum_coeff]

lemma family_diff (p : (Rn d)[X]) :
    ∀ᶠ z in 𝓝 (0 : Cn d), ∀ j, DifferentiableAt ℂ (fun w => (family p w).coeff j) z := by
  filter_upwards [eventually_all.mpr (fun i : Fin (p.natDegree+1) =>
    rep_diff (p.coeff i.val))] with z hz j
  simp only [family_coeff]
  split
  · exact hz ⟨j,by assumption⟩
  exact differentiableAt_const _

lemma family_monic (p : (Rn d)[X]) (hm : p.Monic) :
    ∀ᶠ z in 𝓝 (0 : Cn d), (family p z).Monic ∧ (family p z).natDegree = p.natDegree := by
  have h : rep (p.coeff p.natDegree) =ᶠ[𝓝 0] fun _ => 1 := by
    rw [coeff_natDegree,hm.leadingCoeff]
    exact Germ.coe_eq.mp (rep_eq 1)
  filter_upwards [h] with z hz
  have le : (family p z).natDegree ≤ p.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [family_coeff,ite_eq_right (by omega)]
  have e : (family p z).coeff p.natDegree = 1 := by rw [family_coeff,ite_eq_left (by omega),hz]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ le e,le.antisymm
    (le_natDegree_of_ne_zero (by rw [e]; exact one_ne_zero))⟩

section
variable {I : Type} {l : Filter I} {x : I → Cn d}
/-- Evaluate by composition along a family tending to the origin. -/
def along (h : Tendsto x l (𝓝 0)) : Rn d →+* Germ l ℂ where
  toFun g := g.val.compTendsto x h
  map_zero' := rfl
  map_one' := rfl
  map_add' := by rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩; rfl
  map_mul' := by rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩; rfl

lemma along_rep (h : Tendsto x l (𝓝 0)) (g : Rn d) :
    along h g = Germ.coeRingHom l (rep g ∘ x) := by
  change g.val.compTendsto x h = _
  rw [← rep_eq g]; rfl

lemma along_eval (h : Tendsto x l (𝓝 0)) (p : (Rn d)[X]) (t : I → ℂ) :
    p.eval₂ (along h) (Germ.coeRingHom l t) =
      Germ.coeRingHom l (fun i => (family p (x i)).eval (t i)) := by
  rw [eval₂_eq_sum_range]
  simp only [along_rep,← map_pow,← map_mul,← map_sum]
  congr 1
  ext i
  simp [family,eval_finsetSum,Finset.sum_apply]

end

lemma family_discr (p : (Rn d)[X]) (hm : p.Monic) (hp : 0 < p.natDegree) :
    ∀ᶠ z in 𝓝 (0 : Cn d), (family p z).discr = rep (projectionDelta p) z := by
  let N := p.natDegree
  let L := expand p
  let T := resultant L L.derivative N (N-1)
  have eq {R : Type} [CommRing R] (u : (Cn d → ℂ) →+* R) :
      u T = resultant (L.map u) (L.map u).derivative N (N-1) := by
    rw [derivative_map,resultant_map_map]
  have h : T =ᶠ[𝓝 0] fun z => (-1 : ℂ) ^ (N*(N-1)/2) * rep (projectionDelta p) z := by
    apply Germ.coe_eq.mp
    change Germ.coeRingHom (𝓝 (0 : Cn d)) T = (-1 : Germ (𝓝 (0 : Cn d)) ℂ) ^ (N*(N-1)/2) *
      (rep (projectionDelta p) : Germ (𝓝 (0 : Cn d)) ℂ)
    rw [eq,show L = expand p from rfl,expand_germ,derivative_map,resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp hp),hm.leadingCoeff,mul_one,
      map_mul,map_pow,map_neg,map_one,rep_eq]
    rfl
  filter_upwards [h,family_monic p hm] with z hz H
  have E := eq (Pi.evalRingHom _ z)
  change T z = _ at E
  rw [show L = expand p from rfl,expand_at,← show (family p z).natDegree = N from H.2,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp (H.2.symm ▸ hp)),H.1.leadingCoeff,
    mul_one,H.2,hz] at E
  exact mul_left_cancel₀ (by simp) E.symm

lemma roots_small (i : Fin n) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (0 : Cn d), ∀ w : ℂ, (family (a.W i) z).eval w = 0 → ‖w‖ < r := by
  let p := a.W i
  have H := RootCount.rootsEnterDisc (0 : Cn d)
    (fun j : Fin p.natDegree => fun z => (family p z).coeff j.val) r hr
    (fun j => ((family_diff p).self_of_nhds j.val).continuousAt)
    (fun j => by rw [family_zero,a.specialW,coeff_X_pow,ite_eq_right j.isLt.ne])
  filter_upwards [H,family_monic p (a.minimalW i).1] with z hz he w hw
  apply hz
  change (family p z).eval w = 0 at hw
  rw [eval_eq_sum_range,he.2,Finset.sum_range_succ,
    ← he.2,coeff_natDegree,he.1.leadingCoeff,one_mul,he.2,add_comm] at hw
  rw [← Finset.sum_range (fun j => (family p z).coeff j * w ^ j)]
  exact hw

def join (b : ProjectionBase P d) (z : Cn d) (w : Trans n d → ℂ) : Cn n :=
  b.coords.symm fun i => if h : d ≤ i.val then w ⟨i,h⟩ else z ⟨i.val,by omega⟩

@[simp] lemma base_join (z : Cn d) (w : Trans n d → ℂ) : base b (join b z w) = z := by
  ext i
  simp [base,join,not_le.mpr i.isLt]

@[simp] lemma coord_join (z : Cn d) (w : Trans n d → ℂ) (i : Trans n d) :
    b.coords (join b z w) i.val = w i := by simp [join,i.property]

lemma coords_ext {x y : Cn n} (h : base b x = base b y)
    (e : ∀ i : Trans n d, b.coords x i.val = b.coords y i.val) : x = y := by
  apply b.coords.injective
  ext i
  by_cases hi : d ≤ i.val
  · exact e ⟨i,hi⟩
  exact congrFun h ⟨i.val,by omega⟩

lemma base_diff (b : ProjectionBase P d) : Differentiable ℂ (base b) := by
  have h : Differentiable ℂ b.coords := b.coords.toContinuousLinearEquiv.differentiable
  unfold base; fun_prop

def point (z : Cn d) (t : ℂ) :=
  join b z (fun i => (rep (projectionDelta a.Q) z)⁻¹ * (family (a.B i) z).eval t)

section
variable {I : Type} {l : Filter I} {x : I → Cn n}
lemma along_pull (h : Tendsto x l (𝓝 0)) {z : I → Cn d} (hz : Tendsto z l (𝓝 0))
    (e : ∀ i, base b (x i) = z i) :
    (along h).comp b.pull = along hz := by
  apply RingHom.ext
  intro g
  rw [along_rep hz]
  change (b.pull g).val.compTendsto x h = _
  rw [b.pull_eq _ (rep g) (rep_eq g).symm]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun i => congrArg (rep g) (e i))

lemma along_coord (h : Tendsto x l (𝓝 0)) (i : Fin n) :
    along h (b.z i) = Germ.coeRingHom l (fun j => b.coords (x j) i) := by
  change (b.z i).val.compTendsto x h = _
  rw [b.z_eq]
  rfl

lemma along_form (h : Tendsto x l (𝓝 0)) (c : Fin n → ℂ) (t : Rn n)
    (ht : t.val = (form b c : Germ (𝓝 (0 : Cn n)) ℂ)) :
    along h t = Germ.coeRingHom l (form b c ∘ x) := by
  change t.val.compTendsto x h = _
  rw [ht]; rfl

end

lemma form_mem {R : Type} [CommRing R] (u : Rn n →+* R) (T : Subring R)
    (hb : ∀ f, u (b.pull f) ∈ T) (hz : ∀ i : Trans n d, u (b.z i.val) ∈ T)
    (c : Fin n → ℂ) (t : Rn n) (ht : t.val = (form b c : Germ (𝓝 (0 : Cn n)) ℂ)) :
    u t ∈ T := by
  let k (i : Fin n) : Rn d := ⟨_,fun _ => c i,⟨Set.univ,isOpen_univ,Set.mem_univ _,
    (holomorphicIff isOpen_univ).mpr (differentiableOn_const _)⟩,rfl⟩
  have e : t = ∑ i : Fin n, if d ≤ i.val then b.pull (k i) * b.z i else 0 := by
    apply (germRing (0 : Cn n)).subtype_injective
    rw [map_sum]
    change t.val = _
    rw [ht]
    have eq : form b c = ∑ i : Fin n, if d ≤ i.val then
        (fun x => c i * b.coords x i) else (0 : Cn n → ℂ) := by
      ext x; simp [form,Finset.sum_apply,ite_apply]
    rw [eq]
    change Germ.coeRingHom (𝓝 (0 : Cn n)) _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rw [map_mul]
      change _ = (b.pull (k i)).val * (b.z i).val
      rw [b.pull_eq _ (fun _ => c i) rfl,b.z_eq]
      rfl
    simp
  rw [e,map_sum]
  apply T.sum_mem
  intro i _
  split
  · rw [map_mul]; exact T.mul_mem (hb _) (hz ⟨i,by assumption⟩)
  simp


lemma to_zero {I : Type} {l : Filter I} (x : I → Cn n)
    (hz : Tendsto (base b ∘ x) l (𝓝 0))
    (hw : ∀ i : Trans n d, ∀ᶠ j in l,
      (family (a.W i.val) (base b (x j))).eval (b.coords (x j) i.val) = 0) :
    Tendsto x l (𝓝 0) := by
  have h : Tendsto (b.coords ∘ x) l (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : d ≤ i.val
    · apply Metric.tendsto_nhds.mpr
      intro r hr
      filter_upwards [hz.eventually (roots_small a i r hr),hw ⟨i,hi⟩] with j hj e
      rw [Pi.zero_apply,dist_zero_right]
      exact hj _ e
    exact tendsto_pi_nhds.mp hz ⟨i.val,by omega⟩
  simpa [Function.comp_def] using
    (b.coords.symm.toContinuousLinearEquiv.continuous.tendsto 0).comp h

/- Use the filter of all ordinary roots over bases tending to zero. The W equations
first force the transverse coordinates to tend to zero, so all ambient germs may
then be evaluated along this filter. Repeated division puts every pair of values
in the subring where transfer applies. -/
set_option maxHeartbeats 900000 in
lemma substitute (U : Set (Cn n)) (hU : U ∈ 𝓝 0) (c : Fin n → ℂ) (t : Rn n) (ht : Ideal.Quotient.mk P t = a.theta)
    (he : t.val = (form b c : Germ (𝓝 (0 : Cn n)) ℂ))
    (G : Rn n) (g : Cn n → ℂ) (hG : G ∈ P) (hg : G.val = (g : Germ (𝓝 (0 : Cn n)) ℂ)) :
    ∀ᶠ z in 𝓝 (0 : Cn d), rep (projectionDelta a.Q) z ≠ 0 →
      ∀ w, (family a.Q z).eval w = 0 →
        form b c (point a z w) = w ∧ g (point a z w) = 0 ∧ point a z w ∈ U := by
  let := b.prime
  let Z : Cn d × ℂ → Cn d := Prod.fst
  let Y : Cn d × ℂ → ℂ := Prod.snd
  let D := rep (projectionDelta a.Q)
  let E := {p : Cn d × ℂ | D (Z p) ≠ 0 ∧ (family a.Q (Z p)).eval (Y p) = 0}
  let l := comap Z (𝓝 0) ⊓ 𝓟 E
  have hz : Tendsto Z l (𝓝 0) := tendsto_comap.mono_left inf_le_left
  have H : ∀ᶠ p in l, p ∈ E := eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  let s := along hz
  let y := Germ.coeRingHom l Y
  let v := Germ.coeRingHom l (fun p => (D (Z p))⁻¹)
  have hv : s (projectionDelta a.Q) * v = 1 := by
    rw [show s = along hz from rfl,along_rep]
    exact Germ.coe_eq.mpr (show (fun p => D (Z p) * (D (Z p))⁻¹) =ᶠ[l] fun _ => 1 from
      H.mono fun _ h => mul_inv_cancel₀ h.1)
  have hy : a.Q.eval₂ s y = 0 := by
    unfold s y
    rw [along_eval]
    exact Germ.coe_eq.mpr (H.mono fun _ h => h.2)
  let x := fun p => point a (Z p) (Y p)
  have bx (p) : base b (x p) = Z p := base_join _ _
  have cx (i : Trans n d) :
      Germ.coeRingHom l (fun j => b.coords (x j) i.val) = subst a s y i v := by
    unfold subst s y
    rw [along_eval]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun j => coord_join _ _ i)
  have hw (i : Trans n d) := w_subst a s y v hv hy i
  have hx : Tendsto x l (𝓝 0) := by
    apply to_zero a x (by simpa only [Function.comp_def,bx] using hz)
    intro i
    have e := hw i
    rw [← cx] at e
    unfold s at e
    rw [along_eval] at e
    simp only [bx]
    exact Germ.coe_eq.mp e
  let u := (Ideal.Quotient.mk P).prod (along hx)
  let T := pairs a s y
  have ep : u.comp b.pull = paired (b := b) s := by
    ext1 f
    exact Prod.ext rfl (DFunLike.congr_fun (along_pull hx hz bx) f)
  have ez (i : Trans n d) :
      u (b.z i.val) = (projectionCoordinate b i.val, subst a s y i v) :=
    Prod.ext rfl ((along_coord hx _).trans (cx i))
  have hb (f) : u (b.pull f) ∈ T := by
    change u.comp b.pull f ∈ T
    rw [ep]; exact base_mem _ _ _ _
  have hi (i : Trans n d) : u (b.z i.val) ∈ T := by
    rw [ez]; exact coord_pair a s y v hv i
  have mem (f) : u f ∈ T := by
    apply divide_coords a T u hb _ f
    intro i
    refine ⟨hi i,?_⟩
    rw [ep,ez,projections,(annihilate a _ _ (a.minimalW i.val)).1,hw]
    rfl
  have tr := transfer a s y (isUnit_iff_exists_inv.mpr ⟨_,hv⟩) hy
  have ft : along hx t = y := by
    have ht' : (a.theta,y) ∈ T := ⟨0,X,by simp⟩
    exact sub_eq_zero.mp (tr _ (T.sub_mem (mem t) ht') (sub_eq_zero.mpr ht))
  rw [along_form hx c t he] at ft
  have fg : along hx G = 0 := tr _ (mem G) (Ideal.Quotient.eq_zero_iff_mem.mpr hG)
  change G.val.compTendsto x hx = 0 at fg
  rw [hg] at fg
  have F : ∀ᶠ p in l, form b c (x p) = Y p ∧ g (x p) = 0 ∧ x p ∈ U :=
    (Germ.coe_eq.mp ft).and ((Germ.coe_eq.mp fg).and (hx.eventually hU))
  filter_upwards [eventually_comap.mp (eventually_inf_principal.mp F)] with z h hd w ew
  exact h (z,w) rfl ⟨hd,ew⟩

def equations (c : Fin n → ℂ) (x : Cn n) :=
  (family a.Q (base b x)).eval (form b c x) = 0 ∧
    ∀ i : Trans n d, (family (a.W i.val) (base b x)).eval (b.coords x i.val) = 0 ∧
      rep (projectionDelta a.Q) (base b x) * b.coords x i.val =
      (family (a.B i) (base b x)).eval (form b c x)

variable {k : ℕ} (c : Fin n → ℂ) (t : Rn n) (ht : Ideal.Quotient.mk P t = a.theta)
    (he : t.val = (form b c : Germ (𝓝 (0 : Cn n)) ℂ))
    (G : Fin k → Rn n) (g : Fin k → Cn n → ℂ) (hG : Ideal.span (Set.range G) = P)
    (hg : ∀ i, (G i).val = (g i : Germ (𝓝 (0 : Cn n)) ℂ))

include ht he hG hg in
lemma forward : ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ locus g → equations a c x := by
  let := b.prime
  let l := 𝓝 (0 : Cn n) ⊓ 𝓟 (locus g)
  have h : Tendsto id l (𝓝 0) := tendsto_id.mono_left inf_le_left
  have hz : Tendsto (base b) l (𝓝 0) := by
    have e : base b 0 = 0 := by ext; simp [base]
    exact e ▸ ((base_diff b).continuous.tendsto 0).mono_left inf_le_left
  let u := along h
  let s := along hz
  have ep : u.comp b.pull = s := along_pull h hz (fun _ => rfl)
  have hp : P ≤ RingHom.ker u := by
    rw [← hG,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change (G i).val.compTendsto id h = 0
    rw [hg]
    exact Germ.coe_eq.mpr (eventually_inf_principal.mpr (Eventually.of_forall fun x hx => hx i))
  let v := Ideal.Quotient.lift P u (fun _ h => hp h)
  have ev : v.comp (projectionInclusion b) = s := ep
  have vt : v a.theta = Germ.coeRingHom l (form b c) := by
    rw [← ht]
    exact along_form h c t he
  have vz (i : Fin n) : v (projectionCoordinate b i) =
      Germ.coeRingHom l (fun x => b.coords x i) := along_coord h _
  rw [← eventually_inf_principal]
  change ∀ᶠ x in l, equations a c x
  apply Eventually.and
  · have e := congrArg v (annihilate a _ _ a.minimal).1
    rw [hom_eval₂,ev,vt,map_zero,show s = along hz from rfl,along_eval] at e
    exact Germ.coe_eq.mp e
  apply eventually_all.mpr
  intro i
  have e := congrArg v (annihilate a _ _ (a.minimalW i.val)).1
  have f := congrArg v (a.relation i)
  rw [hom_eval₂,ev,vz,map_zero,show s = along hz from rfl,along_eval] at e
  rw [map_mul,hom_eval₂,ev,vt,vz,← RingHom.comp_apply,ev,
    show s = along hz from rfl,along_eval,along_rep,← map_mul] at f
  exact (Germ.coe_eq.mp e).and (Germ.coe_eq.mp f)


lemma separable {p : ℂ[X]} (hm : p.Monic) (hp : 0 < p.natDegree) (hd : p.discr ≠ 0) :
    p.Separable := by
  apply (isUnit_resultant_iff_isCoprime hm).mp
  rw [natDegree_derivative,resultant_deriv (natDegree_pos_iff_degree_pos.mp hp),hm.leadingCoeff]
  exact isUnit_iff_ne_zero.mpr (by simp [hd])

/-- The implicit graphs can be read from the linear factors in the local
holomorphic cluster factorization at a simple fiber. -/
lemma root_graphs {D : Set (Cn d)} (o : IsOpen D) {z : Cn d} (hz : z ∈ D)
    (Q : Cn d → ℂ[X]) (hQ : ∀ y ∈ D, (Q y).Monic ∧ (Q y).natDegree = (Q z).natDegree)
    (hc : ∀ j, HolomorphicOn (fun y => (Q y).coeff j) D)
    {q : ℕ} (hq : (Q z).natDegree = q) (hp : 0 < q) (hd : (Q z).discr ≠ 0) :
    ∃ V : Set (Cn d), IsOpen V ∧ z ∈ V ∧ V ⊆ D ∧
    ∃ f : Fin q → Cn d → ℂ, (∀ j, DifferentiableOn ℂ (f j) V) ∧
      ∀ y ∈ V, Function.Injective (fun j => f j y) ∧
        ∀ t, (Q y).eval t = 0 ↔ ∃ j, f j y = t := by
  classical
  have hm := (hQ z hz).1
  have hs := separable hm (hq.symm ▸ hp) hd
  let S := (Q z).roots.toFinset
  have card : Fintype.card S = q := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots hs),
      ← (IsAlgClosed.splits (Q z)).natDegree_eq_card_roots,hq]
  let e := (Fintype.equivFinOfCardEq card).symm
  obtain ⟨V,ov,hv,sub,r,hr,dis,L,hl,prod⟩ := NewtonCluster.clusterFactors z Q hz o hQ hc
  let f (w : ℂ) (y : Cn d) := -(L w y).coeff 0
  have deg (w) (hw : w ∈ S) : (Q z).rootMultiplicity w = 1 := by
    apply le_antisymm (rootMultiplicity_le_one_of_separable hs w)
    exact (rootMultiplicity_pos hm.ne_zero).mpr ((mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hw))
  have root (w) (hw : w ∈ S) (y) (hy : y ∈ V) (t : ℂ) :
      (L w y).eval t = 0 ↔ f w y = t := by
    obtain ⟨m,h,_⟩ := (hl w hw).2.2 y hy
    rw [deg w hw] at h
    have H : L w y = X - C (f w y) := by
      simpa [f,m.leadingCoeff] using eq_X_add_C_of_degree_eq_one
        (show (L w y).degree = 1 by rw [degree_eq_natDegree m.ne_zero,h]; rfl)
    rw [H,eval_sub,eval_X,eval_C,sub_eq_zero,eq_comm]
  refine ⟨V,ov,hv,sub,fun j => f (e j),fun j =>
    (powerDifferentiable ((hl _ (e j).property).1 0)).neg,fun y hy => ⟨?_,?_⟩⟩
  · have near (w) (hw : w ∈ S) : f w y ∈ ball w r := by
      obtain ⟨m,_,h⟩ := (hl w hw).2.2 y hy
      exact h _ ((mem_roots m.ne_zero).mpr ((root w hw y hy _).mpr rfl))
    intro i j he
    apply e.injective
    apply Subtype.ext
    by_contra ne
    apply Set.disjoint_left.mp (dis (e i).property (e j).property ne) (near _ (e i).property)
    rw [show f (e i) y = f (e j) y from he]
    exact near _ (e j).property
  intro t
  rw [prod y hy,eval_prod,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨w,hw,hw'⟩
    refine ⟨e.symm ⟨w,hw⟩,?_⟩
    simp only [e.apply_symm_apply]
    exact (root w hw y hy t).mp hw'
  rintro ⟨j,h⟩
  exact ⟨_,(e j).property,(root _ (e j).property y hy t).mpr h⟩


lemma dim_zero (hd : d = 0) : a.q = 1 ∧ projectionDelta a.Q = 1 := by
  subst d
  have h := (family_discr a.Q a.minimal.1 (a.degreeQ.symm ▸ a.positive)).self_of_nhds
  rw [family_zero,a.specialQ,rep_zero] at h
  have nd : (X ^ a.q : ℂ[X]).discr ≠ 0 := by
    rw [h]
    exact fun e => a.nonzero (germZeroDim.1 (e.trans (map_zero _).symm))
  have hs := separable (monic_X_pow a.q) (by rw [natDegree_X_pow]; exact a.positive) nd
  have hh := rootMultiplicity_le_one_of_separable hs 0
  rw [show rootMultiplicity 0 (X ^ a.q : ℂ[X]) = a.q by simpa using rootMultiplicity_X_sub_C_pow (0 : ℂ) a.q] at hh
  have hq : a.q = 1 := Nat.le_antisymm hh a.positive
  exact ⟨hq,a.degreeOne hq⟩

lemma tube_open (r : Trans n d → ℝ) : IsOpen (tube b r) := by
  have C : Continuous b.coords := b.coords.toContinuousLinearEquiv.continuous
  simp only [tube, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

lemma small_coords {x : Cn n} {ε : ℝ} (hε : 0 < ε) {s : Polyradius d}
    (hs : ∀ j, s.val j < ε) (hx : base b x ∈ polydisc 0 s)
    (h : ∀ i : Trans n d, ‖b.coords x i.val‖ < ε) : b.coords x ∈ ball 0 ε := by
  rw [mem_ball,dist_pi_lt_iff hε]
  intro i
  rw [Pi.zero_apply,dist_zero_right]
  by_cases hi : d ≤ i.val
  · exact h ⟨i,hi⟩
  let j : Fin d := ⟨i.val,by omega⟩
  have H := (hx j).trans (hs j)
  rw [Pi.zero_apply,sub_zero] at H
  exact H

/-- Over a compact base set all solutions lie in the closed tube of half the
transverse radii. The generators are continuous throughout that smaller set. -/
lemma proper {ε : ℝ} (hε : 0 < ε) {s : Polyradius d} (hs : ∀ j, s.val j < ε)
    {r : Trans n d → ℝ} (hr : ∀ i, 0 < r i ∧ r i < ε)
    (g : Fin k → Cn n → ℂ)
    (hol : ∀ i, HolomorphicOn (g i) (base b ⁻¹' polydisc 0 s ∩ tube b r))
    (bound : ∀ x ∈ (base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g,
      ∀ i : Trans n d, ‖b.coords x i.val‖ < r i / 2)
    (K : Set (Cn d)) (sub : K ⊆ polydisc 0 s) (hk : IsCompact K) :
    IsCompact (((base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g) ∩ base b ⁻¹' K) := by
  let B := (base b ⁻¹' K) ∩ {x | ∀ i : Trans n d, ‖b.coords x i.val‖ ≤ r i / 2}
  have C : Continuous b.coords := b.coords.toContinuousLinearEquiv.continuous
  have cl : IsClosed B := (hk.isClosed.preimage (base_diff b).continuous).inter
    (by simp only [Set.ofPred_forall]; exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
  have subB : B ⊆ base b ⁻¹' polydisc 0 s ∩ tube b r :=
    fun _ h => ⟨sub h.1,fun i => (h.2 i).trans_lt (half_lt_self (hr i).1)⟩
  have compact : IsCompact B := by
    apply ((isCompact_closedBall (0 : Cn n) ε).image
      b.coords.symm.toContinuousLinearEquiv.continuous).of_isClosed_subset cl
    intro x hx
    have h := subB hx
    exact ⟨b.coords x,ball_subset_closedBall
      (small_coords hε hs h.1 (fun i => (h.2 i).trans (hr i).2)),b.coords.symm_apply_apply x⟩
  let F := fun x => fun i => g i x
  have hc : ContinuousOn F B := continuousOn_pi.mpr fun i =>
    (powerDifferentiable (hol i)).continuousOn.mono subB
  have eq : (((base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g) ∩ base b ⁻¹' K) =
      {x | x ∈ B ∧ F x = 0} := by
    ext x
    exact ⟨fun h => ⟨⟨h.2,fun i => (bound x h.1 i).le⟩,funext h.1.2⟩,
      fun h => ⟨⟨subB h.1,fun i => congrFun h.2 i⟩,h.1.1⟩⟩
  rw [eq]
  exact compact.of_isClosed_subset (cl.isClosed_eq hc continuousOn_const) fun _ h => h.1

lemma finite_fiber {A : Set (Cn n)} {z : Cn d}
    (hm : ∀ i : Trans n d, (family (a.W i.val) z).Monic)
    (h : ∀ x ∈ A, equations a c x) : (A ∩ base b ⁻¹' {z}).Finite := by
  let S (i : Trans n d) := (family (a.W i.val) z).roots.toFinset
  apply Set.Finite.of_injOn (f := fun x (i : Trans n d) => b.coords x i.val) _ _
    (Set.Finite.pi (fun i => (S i).finite_toSet))
  · intro x hx i _
    have e := ((h x hx.1).2 i).1
    rw [show base b x = z from hx.2] at e
    exact Multiset.mem_toFinset.mpr ((mem_roots (hm i).ne_zero).mpr e)
  intro x hx y hy e
  exact coords_ext (b := b) ((show base b x = z from hx.2).trans
    (show base b y = z from hy.2).symm) (fun i => congrFun e i)

lemma central {A : Set (Cn n)} (ha : 0 ∈ A)
    (h : ∀ x ∈ A, equations a c x) : A ∩ base b ⁻¹' {0} = {0} := by
  have e : base b 0 = 0 := by ext; simp [base]
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨⟨ha,e⟩,fun x hx => coords_ext (b := b) ((show base b x = 0 from hx.2).trans e.symm) ?_⟩
  intro i
  have H := ((h x hx.1).2 i).1
  rw [show base b x = 0 from hx.2,family_zero,a.specialW,eval_pow,eval_X] at H
  rw [map_zero,Pi.zero_apply]
  exact eq_zero_of_pow_eq_zero H


lemma point_diff {V : Set (Cn d)} (f : Cn d → ℂ) (hf : DifferentiableOn ℂ f V)
    (hd : DifferentiableOn ℂ (rep (projectionDelta a.Q)) V)
    (hn : ∀ y ∈ V, rep (projectionDelta a.Q) y ≠ 0)
    (hb : ∀ i (j : Fin ((a.B i).natDegree+1)),
      DifferentiableOn ℂ (rep ((a.B i).coeff j.val)) V) :
    DifferentiableOn ℂ (fun y => point a y (f y)) V := by
  unfold point join
  apply b.coords.symm.toContinuousLinearEquiv.differentiable.comp_differentiableOn
  apply differentiableOn_pi.mpr
  intro i
  by_cases h : d ≤ i.val
  · simp only [dite_eq_left h]
    apply (hd.inv hn).mul
    simp only [family,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    apply DifferentiableOn.fun_sum
    intro j hj
    exact (hb ⟨i,h⟩ ⟨j,Finset.mem_range.mp hj⟩).mul (hf.pow _)
  simp only [dite_eq_right h]
  exact (differentiable_apply _).differentiableOn

def Good (r : Trans n d → ℝ) (z : Cn d) : Prop :=
  DifferentiableAt ℂ (rep (projectionDelta a.Q)) z ∧
  (∀ j, DifferentiableAt ℂ (fun y => (family a.Q y).coeff j) z) ∧
  (family a.Q z).Monic ∧ (family a.Q z).natDegree = a.q ∧
  (family a.Q z).discr = rep (projectionDelta a.Q) z ∧
  (∀ i : Trans n d, (family (a.W i.val) z).Monic ∧
    (∀ w : ℂ, (family (a.W i.val) z).eval w = 0 → ‖w‖ < r i / 2) ∧
    ∀ j : Fin ((a.B i).natDegree+1), DifferentiableAt ℂ (rep ((a.B i).coeff j.val)) z) ∧
  (rep (projectionDelta a.Q) z ≠ 0 → ∀ w, (family a.Q z).eval w = 0 →
    form b c (point a z w) = w ∧ point a z w ∈ tube b r ∧ point a z w ∈ locus g)

include ht he hG hg in
lemma good_near (r : Trans n d → ℝ) (hr : ∀ i, 0 < r i) :
    ∀ᶠ z in 𝓝 (0 : Cn d), Good a c g r z := by
  have hU : tube b r ∈ 𝓝 0 :=
    (tube_open _).mem_nhds (fun i => by simpa using hr i)
  have H := substitute a _ hU c t ht he 0 (fun _ => 0) (Ideal.zero_mem P) rfl
  have L (j : Fin k) := substitute a _ hU c t ht he (G j) (g j)
    (by rw [← hG]; exact Ideal.subset_span (Set.mem_range_self j)) (hg j)
  have B (i : Trans n d) := (family_monic _ (a.minimalW i.val).1).and
    ((roots_small a i.val _ (half_pos (hr i))).and (eventually_all.mpr
      (fun j : Fin ((a.B i).natDegree+1) => rep_diff ((a.B i).coeff j.val))))
  filter_upwards [rep_diff (projectionDelta a.Q),family_diff a.Q,family_monic _ a.minimal.1,
    family_discr _ a.minimal.1 (a.degreeQ.symm ▸ a.positive),eventually_all.mpr B,H,
    eventually_all.mpr L] with z hd hc hm heq hb h l
  exact ⟨hd,hc,hm.1,hm.2.trans a.degreeQ,heq,fun i => ⟨(hb i).1.1,(hb i).2⟩,
    fun hn w hw => ⟨(h hn w hw).1,(h hn w hw).2.2,fun j => (l j hn w hw).2.1⟩⟩

lemma recover_point {x : Cn n} {z : Cn d} (hx : equations a c x) (hz : base b x = z)
    (hn : rep (projectionDelta a.Q) z ≠ 0) : point a z (form b c x) = x := by
  subst z
  apply coords_ext (b := b) (base_join _ _)
  intro i
  rw [coord_join,← (hx.2 i).2,inv_mul_cancel_left₀ hn]

lemma ordinary {D : Set (Cn d)} (o : IsOpen D) {r : Trans n d → ℝ}
    (h : ∀ z ∈ D, Good a c g r z)
    (eq : ∀ x ∈ (base b ⁻¹' D ∩ tube b r) ∩ locus g, equations a c x)
    (z : Cn d) (hz : z ∈ D) (hn : rep (projectionDelta a.Q) z ≠ 0) :
    let fiber := fun y => ((base b ⁻¹' D ∩ tube b r) ∩ locus g) ∩ base b ⁻¹' {y}
    Set.BijOn (form b c) (fiber z) {t | (family a.Q z).eval t = 0} ∧
    ∃ V : Set (Cn d), z ∈ V ∧ V ⊆ {y | y ∈ D ∧ rep (projectionDelta a.Q) y ≠ 0} ∧
      ∃ f : Fin a.q → Cn d → Cn n, (∀ j, HolomorphicMapOn (f j) V) ∧
        ∀ y ∈ V, Function.Injective (fun j => f j y) ∧ Set.range (fun j => f j y) = fiber y := by
  intro fiber
  let U := {y | y ∈ D ∧ rep (projectionDelta a.Q) y ≠ 0}
  have hd : DifferentiableOn ℂ (rep (projectionDelta a.Q)) D :=
    fun y hy => (h y hy).1.differentiableWithinAt
  have ou : IsOpen U := hd.continuousOn.isOpen_inter_preimage o isOpen_ne
  have back (y) (hy : y ∈ U) (w) (hw : (family a.Q y).eval w = 0) :
      point a y w ∈ fiber y ∧ form b c (point a y w) = w := by
    obtain ⟨e,hw',hg⟩ := (h y hy.1).2.2.2.2.2.2 hy.2 w hw
    have b0 : base b (point a y w) = y := base_join _ _
    exact ⟨⟨⟨⟨show base b (point a y w) ∈ D from b0.symm ▸ hy.1,hw'⟩,hg⟩,b0⟩,e⟩
  have fw (y) (x) (hx : x ∈ fiber y) : (family a.Q y).eval (form b c x) = 0 := by
    rw [← show base b x = y from hx.2]
    exact (eq _ hx.1).1
  constructor
  · refine ⟨fun x hx => fw _ _ hx,?_,fun w hw =>
      ⟨_,(back z ⟨hz,hn⟩ w hw).1,(back z ⟨hz,hn⟩ w hw).2⟩⟩
    intro x hx y hy e
    exact (recover_point a c (eq _ hx.1) hx.2 hn).symm.trans
      ((congrArg (point a z) e).trans (recover_point a c (eq _ hy.1) hy.2 hn))
  obtain ⟨V,ov,hv,sub,f,df,H⟩ := root_graphs ou (show z ∈ U from ⟨hz,hn⟩) (family a.Q)
    (fun y hy => ⟨(h y hy.1).2.2.1,(h y hy.1).2.2.2.1.trans (h z hz).2.2.2.1.symm⟩)
    (fun j => (holomorphicIff ou).mpr fun y hy => ((h y hy.1).2.1 j).differentiableWithinAt)
    (h z hz).2.2.2.1 a.positive (by rw [(h z hz).2.2.2.2.1]; exact hn)
  refine ⟨V,hv,sub,fun i y => point a y (f i y),fun i => (holomorphicMapIff ov).mpr
    (point_diff a _ (df i) (hd.mono fun _ hy => (sub hy).1) (fun _ hy => (sub hy).2)
      (fun i j y hy => (((h y (sub hy).1).2.2.2.2.2.1 i).2.2 j).differentiableWithinAt)),?_⟩
  intro y hy
  have E (i) := back y (sub hy) (f i y) (( (H y hy).2 _).mpr ⟨i,rfl⟩)
  constructor
  · intro i j e
    exact (H y hy).1 ((E i).2.symm.trans ((congrArg (form b c) e).trans (E j).2))
  ext x
  constructor
  · rintro ⟨i,rfl⟩; exact (E i).1
  intro hx
  obtain ⟨i,hi⟩ := ((H y hy).2 _).mp (fw y x hx)
  exact ⟨i,(congrArg (point a y) hi).trans (recover_point a c (eq x hx.1) hx.2 (sub hy).2)⟩

lemma generator_diff (f : Rn n) (u : Cn n → ℂ)
    (h : f.val = (u : Germ (𝓝 (0 : Cn n)) ℂ)) :
    ∀ᶠ x in 𝓝 (0 : Cn n), DifferentiableAt ℂ u x := by
  have e := Germ.coe_eq.mp ((rep_eq f).trans h)
  filter_upwards [rep_diff f,eventually_eventually_nhds.mpr e] with x H he
  exact H.congr_of_eventuallyEq (EventuallyEq.symm he)

lemma zero_generator (f : Rn n) (hf : f ∈ P) (hp : P.IsPrime)
    (u : Cn n → ℂ) (h : f.val = (u : Germ (𝓝 (0 : Cn n)) ℂ)) : u 0 = 0 := by
  have e : germValue 0 f = u 0 := congrArg Germ.valueRingHom h
  rw [← e]
  by_contra hn
  exact hp.ne_top (P.eq_top_of_isUnit_mem hf ((germUnit _).mpr hn))

set_option maxHeartbeats 800000 in
theorem ordinarySheets : Expected.ordinarySheets := by
  intro n d P b a c t ht he k G g hG hg
  refine ⟨dim_zero a,?_⟩
  have H := (forward a c t ht he G g hG hg).and
    (eventually_all.mpr fun j => generator_diff _ _ (hg j))
  have hsym : Tendsto b.coords.symm (𝓝 0) (𝓝 0) := by
    have L : Continuous b.coords.symm := b.coords.symm.toContinuousLinearEquiv.continuous
    simpa only [map_zero] using L.tendsto 0
  obtain ⟨ε,hε,E⟩ := Metric.mem_nhds_iff.mp (hsym.eventually H)
  refine ⟨ε,hε,fun r hr => ?_⟩
  obtain ⟨η,hη,L⟩ := Metric.mem_nhds_iff.mp (good_near a c t ht he G g hG hg r (fun i => (hr i).1))
  refine ⟨min ε η,lt_min hε hη,fun s hs => ?_⟩
  let D := polydisc (0 : Cn d) s
  let U := base b ⁻¹' D ∩ tube b r
  have hd : IsOpen D := GermSeries.discOpen _
  have hu : IsOpen U := (hd.preimage (base_diff b).continuous).inter (tube_open _)
  have B (z) (hz : z ∈ D) : Good a c g r z := by
    apply L
    rw [mem_ball,dist_pi_lt_iff hη]
    intro j
    rw [dist_eq_norm]
    exact (hz j).trans (lt_min_iff.mp (hs j)).2
  have hsmall (j) := (lt_min_iff.mp (hs j)).1
  have A (x) (hx : x ∈ U) : (x ∈ locus g → equations a c x) ∧
      ∀ i, DifferentiableAt ℂ (g i) x := by
    have h := E (small_coords hε hsmall hx.1 (fun i => (hx.2 i).trans (hr i).2))
    change (b.coords.symm (b.coords x) ∈ locus g → equations a c (b.coords.symm (b.coords x))) ∧
      ∀ i, DifferentiableAt ℂ (g i) (b.coords.symm (b.coords x)) at h
    rwa [b.coords.symm_apply_apply] at h
  have hol (i) : HolomorphicOn (g i) U :=
    (holomorphicIff hu).mpr fun x hx => ((A x hx).2 i).differentiableWithinAt
  have eq (x) (hx : x ∈ U ∩ locus g) : equations a c x := (A x hx.1).1 hx.2
  have bound (x) (hx : x ∈ U ∩ locus g) (i : Trans n d) : ‖b.coords x i.val‖ < r i / 2 :=
    (( (B _ hx.1.1).2.2.2.2.2.1 i).2.1 _ ((eq x hx).2 i).1)
  have h0 : (0 : Cn n) ∈ U ∩ locus g := by
    have e : base b 0 = 0 := by ext; simp [base]
    refine ⟨⟨show base b 0 ∈ D by rw [e]; exact GermSeries.discZero _,
      fun i => by simpa using (hr i).1⟩,fun i => zero_generator (P := P) (G i) ?_ b.prime _ (hg i)⟩
    rw [← hG]; exact Ideal.subset_span (Set.mem_range_self i)
  refine ⟨hol,(holomorphicIff hd).mpr (fun z hz => (B z hz).1.differentiableWithinAt),
    fun j => (holomorphicIff hd).mpr fun z hz => ((B z hz).2.1 j).differentiableWithinAt,
    fun z hz => ?_,eq,proper hε hsmall hr g hol bound,
    fun z hz => finite_fiber a c (fun i => ((B z hz).2.2.2.2.2.1 i).1) eq,
    central a c h0 eq,ordinary a c g hd B eq⟩
  obtain ⟨_,_,m,dg,disc,w,_⟩ := B z hz
  exact ⟨m,dg,disc,fun i => (w i).2.1⟩

theorem zeroIdealSheets : Expected.zeroIdealSheets := by
  intro n d P b a hp
  let := b.prime
  obtain ⟨c,t,ht,he⟩ := a.linearForm
  let G : Fin 0 → Rn n := fun _ => 0
  let g : Fin 0 → Cn n → ℂ := fun _ _ => 0
  have hG : Ideal.span (Set.range G) = P := by rw [hp]; simp
  obtain ⟨ε,hε,h⟩ := (ordinarySheets a c t ht he G g hG (fun _ => rfl)).2
  let r : Trans n d → ℝ := fun _ => ε / 2
  obtain ⟨η,hη,H⟩ := h r (fun _ => ⟨half_pos hε,half_lt_self hε⟩)
  let s : Polyradius d := ⟨fun _ => η/2,fun _ => half_pos hη⟩
  have center := (H s (fun _ => half_lt_self hη)).2.2.2.2.2.2.2.1
  have hd : d = n := by
    apply le_antisymm b.le
    by_contra! lt
    let i : Trans n d := ⟨⟨d,lt⟩,le_rfl⟩
    let w : Trans n d → ℂ := fun _ => ((ε / 4 : ℝ) : ℂ)
    let x := join b 0 w
    have hz : base b x = 0 := base_join _ _
    have hx : x ∈ tube b r := by
      intro j
      rw [show x = join b 0 w from rfl,coord_join]
      simp only [w,r,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ε/4)]
      linarith
    have ex : x = 0 := Set.mem_singleton_iff.mp (center ▸
      (show x ∈ ((base b ⁻¹' polydisc 0 s ∩ tube b r) ∩ locus g) ∩ base b ⁻¹' {0} from
        ⟨⟨⟨show base b x ∈ polydisc 0 s by rw [hz]; exact GermSeries.discZero _,hx⟩,
          fun _ => rfl⟩,hz⟩))
    have ew : b.coords x i.val = w i := coord_join _ _ i
    rw [ex,map_zero,Pi.zero_apply] at ew
    exact (show w i ≠ 0 by unfold w; exact_mod_cast (by positivity : (ε/4 : ℝ) ≠ 0)) ew.symm
  have et : t = 0 := by
    apply Subtype.ext
    rw [he]
    have e : (fun x => ∑ i : Fin n, if d ≤ i.val then c i * b.coords x i else 0) =
        (0 : Cn n → ℂ) := by
      ext x
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (not_le.mpr (hd.symm ▸ i.isLt))
    rw [e]; rfl
  have ht0 : a.theta = 0 := by rw [← ht,et,map_zero]
  have dv := (annihilate a _ _ a.minimal).2 X (by rw [eval₂_X,ht0])
  have le := natDegree_le_of_dvd dv X_ne_zero
  rw [a.degreeQ,natDegree_X] at le
  have hq := le.antisymm a.positive
  exact ⟨hd,hq,a.degreeOne hq⟩

end FourVolumes.AN05.Sheets

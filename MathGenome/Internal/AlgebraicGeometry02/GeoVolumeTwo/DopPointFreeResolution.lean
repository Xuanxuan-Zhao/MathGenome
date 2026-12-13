import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopPointFreeResolution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopPointLocalKoszul

noncomputable section
open CategoryTheory TopologicalSpace Classical
namespace GeoVolumeTwo.DopPointFreeResolution
open AnalyticD Spencer Spencer.Hol Spencer.Coordinates
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {T : TopCat.{0}} {H : Functions T} {n q : ℕ} {U V W : Opens T}
  {x y : Fin n → Sec H.F U} {b : Fin n → Operator H U}
  {E : DModule H} {v : Sec E.F ⊤} {s t : Tuple H n U q}

lemma transfer {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : Index n (q+1) → Fin (q+1) → A) (J : Index n q) :
    f ((∑ I, ∑ j, (-1 : ℤ)^j.val •
      (Pi.single (DopPointLocalKoszul.delete I j) (g I j) : Index n q → A)) J) =
    (∑ I, ∑ j, (-1 : ℤ)^j.val •
      (Pi.single (DopPointLocalKoszul.delete I j) (f (g I j)) : Index n q → B)) J := by
  simp only [Finset.sum_apply,Pi.smul_apply,map_sum,map_zsmul,Pi.single_apply]
  simp only [apply_ite f,map_zero]

lemma badd (y : Fin n → Sec H.F U) (s t : Tuple H n U (q+1)) :
    boundary y (s+t) = boundary y s + boundary y t := by
  funext J
  simp only [boundary,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,Pi.single_apply,
    add_mul,← Finset.sum_add_distrib,← smul_add]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

def bd (y : Fin n → Sec H.F U) (q : ℕ) : Tuple H n U (q+1) →+ Tuple H n U q :=
  AddMonoidHom.mk' (boundary y) (badd y)

lemma bleft (y : Fin n → Sec H.F U) (P : Operator H U) (s : Tuple H n U (q+1)) :
    boundary y (left P s) = left P (boundary y s) := by
  funext J
  have h := transfer (AddMonoidHom.mulLeft P) (fun I j => s I * times H (y (I j))) J
  have m (A : Operator H U) : AddMonoidHom.mulLeft P A = P * A := rfl
  simp only [m,← mul_assoc] at h
  exact h.symm

lemma bres (y : Fin n → Sec H.F U) (h : V ≤ U) (s : Tuple H n U (q+1)) :
    boundary (DopPointLocalKoszul.cut H h y) (res h s) = res h (boundary y s) := by
  let f : Operator H U →+ Operator H V := AddMonoidHom.mk' (cut h) (by intros; rfl)
  funext J
  have e := transfer f (fun I j => s I * times H (y (I j))) J
  have d (A B : Operator H U) : f (A*B) = cut h A * cut h B := rfl
  simp only [d,cutTimes] at e
  exact e.symm

lemma bright (y : Fin n → Sec H.F U) (f : Sec H.F U) (s : Tuple H n U (q+1)) :
    boundary y (fun I => s I * times H f) = fun J => boundary y s J * times H f := by
  funext J
  have h := transfer (AddMonoidHom.mulRight (times H f)) (fun I j => s I * times H (y (I j))) J
  simp only [AddMonoidHom.mulRight_apply,mul_assoc,(commuteTimes _ f).eq] at h
  simpa only [boundary,mul_assoc] using h.symm

lemma goodRes (h : V ≤ U) (hs : IsFreeSection s) : IsFreeSection (res h s) :=
  fun I => Internal.cutDiff h (hs I)
lemma goodLeft {P : Operator H U} (hp : DifferentialOperator P) (hs : IsFreeSection s) :
    IsFreeSection (left P s) := fun I => diffMul hp (hs I)
lemma goodAdd (hs : IsFreeSection s) (ht : IsFreeSection t) : IsFreeSection (s+t) :=
  fun I => diffAdd (hs I) (ht I)
lemma goodNeg (hs : IsFreeSection s) : IsFreeSection (-s) :=
  fun I => (ringD H U).neg_mem (hs I)
lemma goodZero : IsFreeSection (0 : Tuple H n U q) := fun _ => (ringD H U).zero_mem

lemma goodB (y : Fin n → Sec H.F U) {s : Tuple H n U (q+1)} (hs : IsFreeSection s) :
    IsFreeSection (boundary y s) := by
  intro J
  simp only [boundary,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  apply (ringD H U).sum_mem
  intro I _
  apply (ringD H U).sum_mem
  intro j _
  apply (ringD H U).zsmul_mem
  split
  · exact diffMul (hs _) (timesD _)
  · exact (ringD H U).zero_mem

lemma free (I : Index n q) : IsFreeSection (basis H U I) := by
  intro J
  rw [basis,Pi.single_apply]
  split
  · exact (ringD H U).one_mem
  · exact (ringD H U).zero_mem

lemma expansion (s : Tuple H n U q) : (∑ I, left (s I) (basis H U I)) = s := by
  funext J
  simp [Finset.sum_apply,left,basis,Pi.single_apply,mul_ite]

lemma augAdd (E : DModule H) (v : Sec E.F ⊤) {s t : Tuple H n U 0}
    (hs : IsFreeSection s) (ht : IsFreeSection t) :
    aug E v (s+t) = aug E v s + aug E v t := by
  rw [aug,Pi.add_apply,E.add _ _ (hs _) (ht _)]
  rfl

lemma augLeft (E : DModule H) (v : Sec E.F ⊤) {P : Operator H U} (hp : DifferentialOperator P)
    {s : Tuple H n U 0} (hs : IsFreeSection s) :
    aug E v (left P s) = E.act P (aug E v s) := by
  unfold aug left
  rw [E.comp _ _ hp (hs _)]
  rfl

lemma augRes (E : DModule H) (v : Sec E.F ⊤) (h : V ≤ U) {s : Tuple H n U 0}
    (hs : IsFreeSection s) : aug E v (res h s) = restrict E.F h (aug E v s) := by
  unfold aug res
  rw [E.localAction h _ (hs _),Internal.res_res]

structure Stable (C : Tuple H n U q → Prop) : Prop where
  zero : C 0
  add : ∀ {s t}, C s → C t → C (s+t)
  mul : ∀ {P}, DifferentialOperator P → ∀ {s}, C s → C (left P s)

variable {C : Tuple H n U q → Prop}
lemma Stable.sum (c : Stable C) {ι : Type} (a : Finset ι) (f : ι → Tuple H n U q)
    (h : ∀ i, C (f i)) : C (∑ i ∈ a, f i) := by
  induction a using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact c.zero
  | insert i a hi ih => rw [Finset.sum_insert hi]; exact c.add (h i) ih

lemma Stable.sub (c : Stable C) (hs : C s) (ht : C t) : C (s-t) := by
  rw [sub_eq_add_neg,show -t = left (-1) t by funext i; simp [left]]
  exact c.add hs (c.mul ((ringD H U).neg_mem (ringD H U).one_mem) ht)

lemma Stable.scale (c : Stable C) (a : ℂ) (hs : C s) : C (a • s) := by
  rw [show a • s = left (times H (a • H.one U)) s by
    funext i; simp [left,timesScale,timesUnit]]
  exact c.mul (timesD _) hs

lemma Stable.all (c : Stable C) (h : ∀ I, C (basis H U I)) (hs : IsFreeSection s) : C s := by
  rw [← expansion s]
  exact c.sum _ _ fun i => c.mul (hs i) (h i)

lemma imageStable (y : Fin n → Sec H.F U) (z : U) :
    Stable (fun s : Tuple H n U q => LocalImage y s z) := by
  constructor
  · exact ⟨U,le_rfl,z.property,0,goodZero,map_zero (bd _ q)⟩
  · rintro s t ⟨V,h,hz,a,ha,ea⟩ ⟨W,k,kz,d,hd,ed⟩
    have l : V ⊓ W ≤ V := inf_le_left
    have r : V ⊓ W ≤ W := inf_le_right
    refine ⟨V ⊓ W,l.trans h,⟨hz,kz⟩,res l a + res r d,goodAdd (goodRes l ha) (goodRes r hd),?_⟩
    have e₁ := bres (DopPointLocalKoszul.cut H h y) l a
    have e₂ := bres (DopPointLocalKoszul.cut H k y) r d
    rw [DopPointLocalKoszul.cut_cut,ea] at e₁
    rw [DopPointLocalKoszul.cut_cut,ed] at e₂
    rw [badd,e₁,e₂]
    rfl
  · rintro P hp s ⟨V,h,hz,a,ha,ea⟩
    refine ⟨V,h,hz,left (cut h P) a,goodLeft (Internal.cutDiff h hp) ha,?_⟩
    rw [bleft,ea]
    rfl

def liftFn (s : DopPointLocalKoszul.Term H n U q) : Tuple H n U q := fun I => times H (s I)

lemma liftBoundary (y : Fin n → Sec H.F U) (s : DopPointLocalKoszul.Term H n U (q+1)) :
    boundary y (liftFn s) = liftFn (DopPointLocalKoszul.chainBoundary H y s) := by
  let M := (structureSheaf H).toOModule
  let f : Sec H.F U →+ Operator H U := AddMonoidHom.mk' (times H)
    (fun a b => congrArg Prod.fst (HolExtension.coeffAdd (E := M) a b))
  have d (a b : Sec H.F U) : f (H.mul a b) = times H b * times H a := by
    rw [mulComm]
    exact congrArg Prod.fst (HolExtension.coeffMul (E := M) b a)
  funext J
  have e := transfer f (fun I j => H.mul (y (I j)) (s I)) J
  simp only [d] at e
  exact e.symm

lemma liftZero : liftFn (0 : DopPointLocalKoszul.Term H n U q) = 0 :=
  funext fun _ => timesZero _ _

lemma liftBasis (I : Index n q) :
    liftFn (Pi.single I (H.one U)) = basis H U I := by
  funext J
  simp only [liftFn,basis,Pi.single_apply]
  split
  · exact timesUnit _ _
  · exact timesZero _ _

lemma liftImage {a : DopPointLocalKoszul.Term H n U q} {z : U}
    (h : ∃ W : Opens T, ∃ k : W ≤ U, z.val ∈ W ∧
      ∃ t : DopPointLocalKoszul.Term H n W (q+1),
        DopPointLocalKoszul.chainBoundary H (DopPointLocalKoszul.cut H k y) t =
          DopPointLocalKoszul.cut H k a) : LocalImage y (liftFn a) z := by
  obtain ⟨W,k,hz,t,ht⟩ := h
  refine ⟨W,k,hz,liftFn t,fun _ => timesD _,?_⟩
  rw [liftBoundary,ht]
  exact funext fun _ => (cutTimes k _).symm

/-- Left multiplication by the fields preserves the coordinate Koszul cycles. -/
def weight (x : Fin n → Sec H.F U) (b : Fin n → Operator H U) (P : Operator H U) :=
  ∑ i, b i * commutator P (x i)

def remOp (x : Fin n → Sec H.F U) (b : Fin n → Operator H U) (m : ℕ) (P : Operator H U) :=
  weight x b P - (m : ℂ) • P

variable {P : Operator H U} {m : ℕ}

lemma weightComm (a : Chart x b) (P : Operator H U) (j : Fin n) :
    commutator (weight x b P) (x j) =
      weight x b (commutator P (x j)) + commutator P (x j) := by
  have prod (A B : Operator H U) : commutator (A*B) (x j) =
      A*commutator B (x j) + commutator A (x j)*B := by
    unfold Coordinates.commutator
    simp only [mul_sub,sub_mul,mul_assoc]
    abel
  have sum (f : Fin n → Operator H U) :
      commutator (∑ i, f i) (x j) = ∑ i, commutator (f i) (x j) := by
    unfold Coordinates.commutator
    rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  unfold weight
  rw [sum]
  simp only [prod,a.dual,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [doubleComm]

lemma remLower (a : Chart x b) (t : Natural P) (p : orderTest (m+1) P) :
    orderTest m (remOp x b m P) := by
  induction m generalizing P with
  | zero =>
    have e (i) : commutator P (x i) = 0 := by
      have z := commTest p (x i)
      rwa [orderTest] at z
    simp [orderTest,remOp,weight,e]
  | succ m ih =>
    have hn : Natural (remOp x b (m+1) P) := by
      refine natSub (natSum _ _ (fun i => natProd (a.field i).1 (commNat t _))) ?_
      intro V h W k f
      change restrict H.F k (((m+1 : ℕ) : ℂ) • P ⟨V,h⟩ f) = _
      rw [map_smul,t V h W k]
      rfl
    apply lower a hn (testSub (testSum _ _ ?_) (testScale _ p))
    · intro j
      have z (A : Operator H U) (c : ℂ) :
          commutator (A - c • P) (x j) = commutator A (x j) - c • commutator P (x j) := by
        unfold Coordinates.commutator
        rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_sub]
        abel
      unfold remOp
      rw [z,weightComm a,Nat.cast_succ,add_smul,one_smul,add_sub_add_right_eq_sub]
      exact ih (commNat t _) (commTest p _)
    · intro i
      convert testMul (fieldTest (a.field i)) (commTest p (x i)) using 1
      omega

/-- A stable class of cycles closed under coordinate commutators is generated,
up to any stable target predicate, by its order zero part. -/
lemma descent {B : Tuple H n U q → Prop} (a : Chart x b)
    (c : Stable C) (d : Stable B) (valid : ∀ s, C s → IsFreeSection s)
    (comm : ∀ s, C s → ∀ f : Sec H.F U, C (fun I => commutator (s I) f))
    (base : ∀ f, C (liftFn f) → B (liftFn f))
    (hs : C s) (bound : ∀ I, orderTest (m+1) (s I)) : B s := by
  induction m generalizing s with
  | zero =>
    have e : s = liftFn (fun I => Hol.ev H (s I) (H.one U)) :=
      funext fun I => orderZero (valid s hs I).1 (bound I)
    rw [e] at hs ⊢
    exact base _ hs
  | succ m ih =>
    let w := fun i => left (b i) (fun I => commutator (s I) (x i))
    have cw : C (∑ i, w i) :=
      c.sum _ _ fun i => c.mul (vectorD (a.field i)) (comm s hs _)
    have bw : B (∑ i, w i) :=
      d.sum _ _ fun i => d.mul (vectorD (a.field i))
        (ih (comm s hs _) fun I => commTest (bound I) _)
    let r : ℂ := ((m+1 : ℕ) : ℂ)
    have br : B ((∑ i, w i) - r • s) := by
      apply ih (c.sub cw (c.scale r hs))
      intro I
      rw [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply]
      exact remLower a (valid s hs I).1 (bound I)
    have bs := d.sub bw br
    rw [sub_sub_cancel] at bs
    have hr : r ≠ 0 := by unfold r; exact_mod_cast Nat.succ_ne_zero m
    simpa only [inv_smul_smul₀ hr] using d.scale r⁻¹ bs

def cyc (y : Fin n → Sec H.F U) (s : Tuple H n U (q+1)) :=
  IsFreeSection s ∧ boundary y s = 0
def ker (E : DModule H) (v : Sec E.F ⊤) (s : Tuple H n U 0) :=
  IsFreeSection s ∧ aug E v s = 0

lemma cycStable (y : Fin n → Sec H.F U) : Stable (cyc (q := q) y) := by
  constructor
  · exact ⟨goodZero,map_zero (bd y q)⟩
  · rintro s t ⟨hs,es⟩ ⟨ht,et⟩
    exact ⟨goodAdd hs ht,by rw [badd,es,et,add_zero]⟩
  · rintro P hp s ⟨hs,es⟩
    exact ⟨goodLeft hp hs,by rw [bleft,es]; funext I; simp [left]⟩

lemma kerStable (E : DModule H) (v : Sec E.F ⊤) : Stable (ker (U := U) (n := n) E v) := by
  constructor
  · exact ⟨goodZero,actionZero E _⟩
  · rintro s t ⟨hs,es⟩ ⟨ht,et⟩
    exact ⟨goodAdd hs ht,by rw [augAdd E v hs ht,es,et,add_zero]⟩
  · rintro P hp s ⟨hs,es⟩
    exact ⟨goodLeft hp hs,by rw [augLeft E v hp hs,es,map_zero]⟩

lemma preStable (y : Fin n → Sec H.F U) (c : Stable C) :
    Stable (fun s : Tuple H n U (q+1) => C (boundary y s)) := by
  constructor
  · change C (bd y q 0)
    rw [map_zero]
    exact c.zero
  · intro s t hs ht
    rw [badd]
    exact c.add hs ht
  · intro P hp s hs
    rw [bleft]
    exact c.mul hp hs

lemma cycComm (s : Tuple H n U (q+1)) (hs : cyc y s) (f : Sec H.F U) :
    cyc y (fun I => commutator (s I) f) := by
  apply (cycStable y).sub (s := fun I => s I * times H f)
    (t := left (times H f) s) _ ((cycStable y).mul (timesD f) hs)
  exact ⟨fun I => diffMul (hs.1 I) (timesD f),by rw [bright,hs.2]; funext J; simp⟩

variable {p : U}
lemma vacuum (a : PointBasis p b E v) (hz : p.val ∈ V) (f : Sec H.F V) :
    E.mul f (restrict E.F le_top v) =
      H.ev V f ⟨p.val,hz⟩ • restrict E.F le_top v := by
  have e := a.2.1 V hz (f - H.ev V f ⟨p.val,hz⟩ • H.one V)
    (by simp [map_sub,map_smul,H.unit])
  rw [map_sub,map_smul,E.unit,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,sub_eq_zero] at e
  exact e

lemma kerComm (a : PointBasis p b E v) (s : Tuple H n V 0) (hs : ker E v s) (f : Sec H.F V) :
    ker E v (fun I => commutator (s I) f) := by
  apply (kerStable E v).sub (s := fun I => s I * times H f)
    (t := left (times H f) s) _ ((kerStable E v).mul (timesD f) hs)
  refine ⟨fun I => diffMul (hs.1 I) (timesD f),?_⟩
  by_cases hz : p.val ∈ V
  · unfold aug
    rw [E.comp _ _ (hs.1 _) (timesD f),E.functions,Module.End.mul_apply,
      vacuum a hz,map_smul]
    change _ • aug E v s = 0
    rw [hs.2,smul_zero]
  · exact (a.1 V hz).elim _ _

lemma onto (a : PointBasis p b E v) (hb : ∀ i, VectorField (b i)) (h : V ≤ U)
    (w : Sec E.F V) : ∃ s : Tuple H n V 0, IsFreeSection s ∧ aug E v s = w := by
  by_cases hz : p.val ∈ V
  · obtain ⟨e,he,hd⟩ := a.2.2 V h hz
    have gen (r : MvPolynomial (Fin n) ℂ) : ∃ P : Operator H V, DifferentialOperator P ∧
        e (E.act P (restrict E.F le_top v)) = r := by
      induction r using MvPolynomial.induction_on with
      | C c =>
        refine ⟨times H (c • H.one V),timesD _,?_⟩
        rw [E.functions,map_smul,E.unit,LinearMap.smul_apply,Module.End.one_apply,
          map_smul,he,MvPolynomial.smul_eq_C_mul,mul_one]
      | add r t ir it =>
        obtain ⟨P,hP,rfl⟩ := ir
        obtain ⟨Q,hQ,rfl⟩ := it
        exact ⟨P+Q,diffAdd hP hQ,by rw [E.add _ _ hP hQ,LinearMap.add_apply,map_add]⟩
      | mul_X r i ir =>
        obtain ⟨P,hP,rfl⟩ := ir
        have hi := Internal.cutDiff h (vectorD (hb i))
        refine ⟨cut h (b i) * P,diffMul hi hP,?_⟩
        rw [E.comp _ _ hi hP,Module.End.mul_apply,hd,mul_comm]
    obtain ⟨P,hP,eP⟩ := gen (e w)
    exact ⟨fun _ => P,fun _ => hP,e.injective eP⟩
  · exact ⟨0,goodZero,(a.1 V hz).elim _ _⟩

lemma kerFn (a : PointBasis p b E v) (h : V ≤ U)
    (s : DopPointLocalKoszul.Term H n V 0) :
    ker E v (liftFn s) ↔ ∀ z : V, z.val = p.val → ∀ I, H.ev V (s I) z = 0 := by
  have e : aug E v (liftFn s) = E.mul (s (empty n)) (restrict E.F le_top v) := by
    unfold aug liftFn
    rw [E.functions]
  constructor
  · intro hs z hz I
    have hp : p.val ∈ V := hz ▸ z.property
    obtain ⟨u,hu,_⟩ := a.2.2 V h hp
    have k := hs.2
    rw [e,vacuum a hp] at k
    have g := congrArg u k
    rw [map_smul,hu,map_zero] at g
    rw [show I = empty n by ext i; exact Fin.elim0 i,show z = ⟨p.val,hp⟩ from Subtype.ext hz]
    exact (smul_eq_zero.mp g).resolve_right one_ne_zero
  · intro hs
    refine ⟨fun _ => timesD _,?_⟩
    rw [e]
    by_cases hp : p.val ∈ V
    · exact a.2.1 V hp _ (hs ⟨_,hp⟩ rfl _)
    · exact (a.1 V hp).elim _ _

lemma square (y : Fin n → Sec H.F U)
    (sq : ∀ q (s : DopPointLocalKoszul.Term H n U (q+2)),
      DopPointLocalKoszul.chainBoundary H y (DopPointLocalKoszul.chainBoundary H y s) = 0)
    (s : Tuple H n U (q+2)) (hs : IsFreeSection s) : boundary y (boundary y s) = 0 := by
  suffices cyc y (boundary y s) from this.2
  apply (preStable y (cycStable y)).all _ hs
  intro I
  refine ⟨goodB y (free _),?_⟩
  rw [← liftBasis,liftBoundary,liftBoundary,sq,liftZero]

lemma augD (a : PointBasis p b E v) (h : V ≤ U) (y : Fin n → Sec H.F V)
    (hy : ∀ z : V, z.val = p.val → ∀ i, H.ev V (y i) z = 0)
    (s : Tuple H n V 1) (hs : IsFreeSection s) : aug E v (boundary y s) = 0 := by
  suffices ker E v (boundary y s) from this.2
  apply (preStable y (kerStable E v)).all _ hs
  intro I
  rw [← liftBasis,liftBoundary,kerFn a h]
  exact fun z hz => DopPointLocalKoszul.eval_chain y z (hy z hz) _

lemma shrinkImage (h : V ≤ U) (z : U) (hz : z.val ∈ V)
    (e : LocalImage (DopPointLocalKoszul.cut H h y) (res h s) ⟨z.val,hz⟩) :
    LocalImage y s z := by
  obtain ⟨W,k,hw,t,ht,et⟩ := e
  rw [DopPointLocalKoszul.cut_cut] at et
  exact ⟨W,k.trans h,hw,t,ht,et⟩

lemma positive (a : Chart x b) (ex : DopPointLocalKoszul.ExactChart H p y)
    (h : V ≤ U) (s : Tuple H n V (q+1)) (hs : IsFreeSection s)
    (e : boundary (DopPointLocalKoszul.cut H h y) s = 0) (z : V) :
    LocalImage (DopPointLocalKoszul.cut H h y) s z := by
  obtain ⟨W,k,hz,m,hm⟩ := commonBound s hs z.val z.property Finset.univ
  apply shrinkImage k z hz
  rw [DopPointLocalKoszul.cut_cut]
  let u := DopPointLocalKoszul.cut H (k.trans h) y
  have hc : cyc u (res k s) := by
    refine ⟨goodRes k hs,?_⟩
    have r := bres (DopPointLocalKoszul.cut H h y) k s
    rw [DopPointLocalKoszul.cut_cut,e] at r
    exact r
  refine descent (m := m) (a.sub (k.trans h)) (cycStable u) (imageStable u _)
    (fun _ t => t.1) cycComm ?_ hc (fun I => hm I (Finset.mem_univ _))
  intro f hf
  have he := hf.2
  rw [liftBoundary,← liftZero] at he
  have ef : DopPointLocalKoszul.chainBoundary H u f = 0 :=
    funext fun I => HolExtension.timesInj (congrFun he I)
  exact liftImage ((ex W (k.trans h)).2.2.1 q f ef _)

lemma atZero (a : Chart x b) (ex : DopPointLocalKoszul.ExactChart H p y)
    (pt : PointBasis p b E v) (h : V ≤ U) (s : Tuple H n V 0) (hs : IsFreeSection s)
    (e : aug E v s = 0) (z : V) : LocalImage (DopPointLocalKoszul.cut H h y) s z := by
  obtain ⟨W,k,hz,m,hm⟩ := commonBound s hs z.val z.property Finset.univ
  apply shrinkImage k z hz
  rw [DopPointLocalKoszul.cut_cut]
  have hc : ker E v (res k s) := ⟨goodRes k hs,by rw [augRes E v k hs,e,map_zero]⟩
  refine descent (m := m) (a.sub (k.trans h)) (kerStable E v) (imageStable _ _)
    (fun _ t => t.1) (kerComm pt) ?_ hc (fun I => hm I (Finset.mem_univ _))
  intro f hf
  exact liftImage (((ex W (k.trans h)).2.2.2.1 f _).mp ((kerFn pt (k.trans h) f).mp hf _))

theorem resolution : Statement := by
  intro T H n e he U x b hx hb hd ht p E v pt V h
  have a : Chart x b := ⟨hb,hd,ht⟩
  have ex := DopPointLocalKoszul.exactChart (H := H) (e := e) he x hx p
  refine ⟨fun _ => free,fun _ => expansion,fun _ _ => goodB _,fun _ => badd _,
    fun _ => bleft _,fun _ k _ => bres _ k,fun _ _ => augAdd E v,
    fun _ hp _ => augLeft E v hp,fun _ k _ => augRes E v k,
    fun _ => square _ (ex V h).1,augD pt h _ ?_,fun _ => positive a ex h,
    atZero a ex pt h,onto pt hb h⟩
  intro z hz i
  unfold DopPointLocalKoszul.cut DopPointLocalKoszul.centered
  rw [H.natural,show (⟨z.val,h z.property⟩ : U) = p from Subtype.ext hz]
  simp [map_sub,map_smul,H.unit]

theorem coordinateResolution {T : TopCat.{0}} {H : Functions T} {n : ℕ}
    {e : OpenPartialHomeomorph T (Model n)} (a : Suitable H e)
    (p : domain e) (E : DModule H) (v : Sec E.F ⊤)
    (h : PointBasis p (field a) E v) :
    ∀ V (k : V ≤ domain e), PointResolution
      (DopPointLocalKoszul.cut H k (DopPointLocalKoszul.centered H (coordinate a) p)) E v :=
  resolution e a (coordinate a) (field a) (fun i => (coordExists a i).choose_spec)
    (chart a).field (chart a).dual (chart a).detect p E v h
end GeoVolumeTwo.DopPointFreeResolution

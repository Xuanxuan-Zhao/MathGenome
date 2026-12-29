import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FilteredResolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DivisorResolution
import Mathlib.Algebra.Module.Projective
noncomputable section
universe u
namespace JointExpansions.AN19.Divisor
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filtered AnalyticSpec OperatorSpec JetSpec SymbolSpec
set_option maxHeartbeats 1500000
variable {D : Type u} [Ring D] {B : Order D}


/-- Recover ideal membership from the finitely many homogeneous parts of a Rees representative. -/
lemma parts {I : Ideal (Gr B)} {y : Gr B}
    (h : ∀ k : ℤ, proj B k y ∈ I) : y ∈ I := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  choose q hq eq using fun n => rep (p.property n)
  have hp : p = ∑ i ∈ Finset.range (p.val.natDegree+1), q i := by
    apply Subtype.ext
    change p.val = (Filtered.rees B).subtype _
    rw [map_sum]
    refine p.val.as_sum_range_C_mul_X_pow.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    change _ = (q i).val
    simp [hq,Polynomial.C_mul_X_pow_eq_monomial]
  rw [hp,map_sum]
  apply I.sum_mem
  intro i _
  rw [← eq]
  simpa [proj_mk] using h i

lemma dropZ {z : D} (hz : z ∈ B.F 0) {k : ℤ} {a : D} (ha : a ∈ B.F k) :
    a*z-z*a ∈ B.F (k-1) := by
  by_cases h : k < 0
  · simp [B.low k h a ha]
  lift k to ℕ using le_of_not_gt h
  simpa using B.drop k 0 a z ha (by simpa using hz)

lemma liftPart (B : Order D) (k : ℤ) (y : Gr B) : ∃ a ∈ B.F k, top B k a = proj B k y :=
  (goodBase B).lift k y

/-- Commuting with an order-zero coordinate lowers degree by one. Only the degree k input is used. -/
def diff (B : Order D) (z : D) (k : ℤ) (y : Gr B) :=
  let a := (liftPart B k y).choose
  top B (k-1) (a*z-z*a)

lemma diff_eq {z : D} (hz : z ∈ B.F 0) {k : ℤ} {a : D} (ha : a ∈ B.F k)
    {y : Gr B} (e : top B k a = proj B k y) :
    diff B z k y = top B (k-1) (a*z-z*a) := by
  let b := (liftPart B k y).choose
  obtain ⟨hb,eb⟩ := (liftPart B k y).choose_spec
  change top B (k-1) (b*z-z*b) = _
  have h := ((top_zero_iff ((B.F _).sub_mem hb ha))).mp (by rw [top_sub hb ha,eb,e,sub_self])
  apply sub_eq_zero.mp
  rw [← top_sub (dropZ hz hb) (dropZ hz ha)]
  apply (top_zero_iff ((B.F _).sub_mem (dropZ hz hb) (dropZ hz ha))).mpr
  simpa only [sub_mul,mul_sub,sub_sub_sub_comm (b*z) (a*z)] using
    (show (b-a)*z-z*(b-a) ∈ B.F (k-1-1) from dropZ hz h)

lemma diff_sub {z : D} (hz : z ∈ B.F 0) (k : ℤ) (x y : Gr B) :
    diff B z k (x-y) = diff B z k x - diff B z k y := by
  obtain ⟨a,ha,e⟩ := liftPart B k x
  obtain ⟨b,hb,f⟩ := liftPart B k y
  rw [diff_eq hz ha e,diff_eq hz hb f,diff_eq hz ((B.F _).sub_mem ha hb)
    (by rw [top_sub ha hb,e,f,proj_sub]),← top_sub (dropZ hz ha) (dropZ hz hb),
    sub_mul,mul_sub,sub_sub_sub_comm (a*z) (b*z)]

lemma mult {k : ℤ} {a b : D} {d : ℕ} (ha : a ∈ B.F k) (hb : b ∈ B.F d) :
    top B (k+d) (a*b) = top B d b * top B k a := by
  simpa using top_mul (k := k+d) (a := a) (by simpa using ha) hb

lemma diff_comm {z b : D} (hz : z ∈ B.F 0) {d : ℕ} (hb : b ∈ B.F d)
    (hc : Commute b z) (k : ℤ) (y : Gr B) :
    diff B z k (top B d b * y) = top B d b * diff B z (k-d) y := by
  obtain ⟨a,ha,e⟩ := liftPart B (k-d) y
  have m := B.mul ha hb
  rw [sub_add_cancel] at m
  rw [diff_eq hz ha e,diff_eq hz m (by rw [top_mul ha hb,e,proj_mul hb]),
    show a*b*z-z*(a*b) = (a*z-z*a)*b by rw [sub_mul,mul_assoc,mul_assoc,hc.eq,mul_assoc z],
    ← mult (dropZ hz ha) hb,show k-d-1+d=k-1 by omega]

lemma diff_var {z b : D} (hz : z ∈ B.F 0) (hb : b ∈ B.F (↑(1:ℕ)))
    (hc : b*z-z*b = 1) (k : ℤ) (y : Gr B) :
    diff B z (k+1) (top B 1 b * y) = proj B k y + top B 1 b * diff B z k y := by
  obtain ⟨a,ha,e⟩ := liftPart B k y
  have m := B.mul ha hb
  rw [Nat.cast_one] at m
  have E : top B (k+1) (a*b) = proj B (k+1) (top B 1 b*y) := by
    have t := mult ha hb
    rw [Nat.cast_one] at t
    have w := proj_mul (d:=1) hb (k+1) y
    rw [Nat.cast_one,add_sub_cancel_right] at w
    rw [t,e,w]
  have f := mult (dropZ hz ha) hb
  rw [Nat.cast_one,sub_add_cancel] at f
  have g := B.mul (dropZ hz ha) hb
  rw [Nat.cast_one,sub_add_cancel] at g
  rw [diff_eq hz ha e,diff_eq hz m E,add_sub_cancel_right,← e,← f,
    show a*b*z-z*(a*b) = a+(a*z-z*a)*b by
      rw [mul_assoc,sub_eq_iff_eq_add.mp hc,mul_add,mul_one,sub_mul,mul_assoc,mul_assoc,add_sub_assoc]]
  exact (goodBase B).add ha g


lemma stable {z : D} (hz : z ∈ B.F 0) {s : List (Gr B)}
    (hs : ∀ r ∈ s, ∃ (d : ℕ) (a : D), a ∈ B.F d ∧ Commute a z ∧ r = top B d a)
    (k : ℤ) {y : Gr B} (hy : y ∈ Koszul.symbols s) :
    proj B k y ∈ Koszul.symbols s ∧ diff B z k y ∈ Koszul.symbols s := by
  let I := Koszul.symbols s
  have sub (a b : Gr B) (ha : proj B k a ∈ I ∧ diff B z k a ∈ I)
      (hb : proj B k b ∈ I ∧ diff B z k b ∈ I) :
      proj B k (a-b) ∈ I ∧ diff B z k (a-b) ∈ I := by
    rw [proj_sub,diff_sub hz]
    exact ⟨I.sub_mem ha.1 hb.1,I.sub_mem ha.2 hb.2⟩
  have zero : proj B k 0 ∈ I ∧ diff B z k 0 ∈ I := by
    have t := diff_sub hz k 0 0
    have u := proj_sub (B:=B) k 0 0
    rw [sub_self,sub_self] at t u
    simp [t,u]
  suffices ∀ c : Gr B, proj B k (y*c) ∈ I ∧ diff B z k (y*c) ∈ I by
    simpa using this 1
  change y ∈ Submodule.span (Gr B) {a | a ∈ s} at hy
  induction hy using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨d,a,ha,hc,rfl⟩ := hs r hr
    intro c
    rw [proj_mul ha,diff_comm hz ha hc]
    have h : top B d a ∈ I := Ideal.subset_span hr
    exact ⟨I.mul_mem_right _ h,I.mul_mem_right _ h⟩
  | zero => simpa using fun _ : Gr B => zero
  | add a b _ _ ia ib =>
    intro c
    rw [add_mul,← sub_neg_eq_add,← zero_sub (b*c)]
    exact sub _ _ (ia c) (sub _ _ zero (ib c))
  | smul c a _ ih =>
    intro r
    rw [smul_eq_mul,mul_comm c,mul_assoc]
    exact ih _

lemma diff_pow {z b : D} (hz : z ∈ B.F 0) (hb : b ∈ B.F (↑(1:ℕ)))
    (hc : b*z-z*b = 1) (k : ℤ) (y : Gr B) (m : ℕ) :
    let X := top B 1 b
    diff B z (k+m+1) (X^(m+1)*y) =
      (↑(m+1 : ℕ) : Gr B)*X^m*proj B k y + X^(m+1)*diff B z k y := by
  let X := top B 1 b
  have pp (r : ℕ) : proj B (k+r) (X^r*y) = X^r*proj B k y := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h := proj_mul (d:=1) hb (k+r+1) (X^r*y)
      rw [Nat.cast_one,add_sub_cancel_right,ih] at h
      rw [Nat.cast_succ,← add_assoc,pow_succ',mul_assoc,mul_assoc]
      exact h
  dsimp only
  induction m with
  | zero => simpa using diff_var hz hb hc k y
  | succ m ih =>
    rw [pow_succ' _ (m+1),mul_assoc,diff_var hz hb hc,pp (m+1),Nat.cast_succ,← add_assoc,ih]
    unfold X
    push_cast
    ring

/-- Descend in degree to cancel a fiber variable X modulo earlier symbols.
If X^(m+1) w belongs to the ideal, differentiate and multiply by X.
Then X^(m+2) dw belongs to the ideal. Cancel one X by induction on degree
and subtract the resulting term from the differentiated relation. The remaining
factor m+1 is a unit. This handles arbitrary powers in the induction. -/
lemma variable_regular {z b : D} (hz : z ∈ B.F 0) (hb : b ∈ B.F (↑(1:ℕ)))
    (hc : b*z-z*b = 1) {s : List (Gr B)}
    (hs : ∀ r ∈ s, ∃ (d : ℕ) (a : D), a ∈ B.F d ∧ Commute a z ∧ r = top B d a)
    (hu : ∀ m : ℕ, IsUnit (↑(m+1 : ℕ) : Gr B))
    (y : Gr B) (hy : top B 1 b * y ∈ Koszul.symbols s) : y ∈ Koszul.symbols s := by
  let X := top B 1 b
  let I := Koszul.symbols s
  have step (r : ℕ) : ∀ k : ℤ, k < r → ∀ w : Gr B, proj B k w = w →
      ∀ m : ℕ, X^(m+1)*w ∈ I → X^m*w ∈ I := by
    induction r with
    | zero =>
      intro k hk w hw m _
      have t : w = 0 := by simpa [proj,top,show ¬ 0 ≤ k by omega] using hw.symm
      simp [t]
    | succ r ih =>
      intro k hk w hw m h
      have t := (stable hz hs (k+m+1) h).2
      rw [diff_pow hz hb hc k w m,hw] at t
      change (↑(m+1 : ℕ) : Gr B)*X^m*w + X^(m+1)*diff B z k w ∈ I at t
      have fix : proj B (k-1) (diff B z k w) = diff B z k w :=
        proj_top (dropZ hz (liftPart B k w).choose_spec.1)
      have l := I.mul_mem_left X t
      rw [mul_add,← mul_assoc X (X^(m+1)),← pow_succ',mul_left_comm X,
        ← mul_assoc _ X w,mul_assoc _ (X^m) X,← pow_succ,mul_assoc] at l
      have g := ih (k-1) (by omega) _ fix (m+1)
        (by simpa [mul_assoc] using I.sub_mem l (I.mul_mem_left (↑(m+1 : ℕ)) h))
      obtain ⟨u,eu⟩ := hu m
      have a := I.sub_mem t g
      rw [add_sub_cancel_right,mul_assoc,← eu] at a
      simpa using I.mul_mem_left (↑u⁻¹) a
  apply parts
  intro k
  obtain ⟨a,ha,ea⟩ := liftPart B k y
  have g := (stable hz hs (k+1) hy).1
  have p := proj_mul (d:=1) hb (k+1) y
  rw [Nat.cast_one,add_sub_cancel_right] at p
  rw [p,← ea] at g
  rw [← ea]
  simpa using step k.toNat.succ k (by omega) _ (proj_top ha) 0 (by simpa [X] using g)


section
variable {L M N : Type u} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
  [Module D L] [Module D M] [Module D N]
def Split (f : M →ₗ[D] L) := {s : L →ₗ[D] M // ∀ x, f (s (f x)) = f x}

/-- Lift the residual identity through the next differential using freeness. -/
lemma nextSplit (f : M →ₗ[D] L) (g : N →ₗ[D] M) (fr : Module.Free D M)
    (sq : ∀ x, f (g x) = 0) (ex : ∀ x, f x = 0 → ∃ y, g y = x) (s : Split f) :
    ∃ t : Split g, ∀ x, g (t.val x) + s.val (f x) = x := by
  letI := fr
  let a := LinearMap.id - s.val.comp f
  have h (x : M) : a x ∈ LinearMap.range g := ex _ (by
    change f (x - s.val (f x)) = 0
    rw [map_sub,s.property,sub_self])
  obtain ⟨t,e⟩ := Module.projective_lifting_property g.rangeRestrict
    (a.codRestrict _ h) (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  have E (x : M) : g (t x) = x - s.val (f x) :=
    congrArg Subtype.val (DFunLike.congr_fun e x)
  exact ⟨⟨t,fun x => by rw [E,sq,map_zero,sub_zero]⟩,fun x => by
    change g (t x) + _ = _
    rw [E,sub_add_cancel]⟩
end

lemma contraction {s : Ops D} (h : resolution B s) (u : (1:D) ∈ leftIdeal s) :
    contractible (chain B s) := by
  let C := chain B s
  obtain ⟨_,fr,_,_,ran,sq,sq',ex,ex',_⟩ := h
  rw [← ran] at u
  obtain ⟨x,hx⟩ := u
  let a : D →ₗ[D] (C.pos 0).M := LinearMap.toSpanSingleton D _ x
  have ha (b : D) : C.first.f (a b) = b := by
    change C.first.f (b • x) = b
    rw [map_smul,show C.first.f x = (1:D) from hx]
    exact mul_one b
  obtain ⟨t,ht⟩ := nextSplit C.first.f (C.higher 0).f (fr 0) sq ex
    ⟨a,fun _ => ha _⟩
  let step (n : ℕ) := nextSplit (C.higher n).f (C.higher (n+1)).f (fr (n+1)) (sq' n) (ex' n)
  let T : ∀ n, Split (C.higher n).f := Nat.rec t (fun n v => (step n v).choose)
  exact ⟨a,fun n => (T n).val,ha,ht,fun n => (step n (T n)).choose_spec⟩



open TopCat.Presheaf Filter Topology
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {n : ℕ} (e : coordinateChart A n) {U : Opens X} (h : U ≤ chartDomain e)

def Der (j : Fin n) (P : filtration O U 1) : Prop :=
  (∃ a : Coefficients O n 1 U, Normal O e P.val.val a ∧
    ∀ α, a α = if α.val = Pi.single j 1 then 1 else 0) ∧
    ∀ x ζ, symbol O e 1 P.val x ζ = ζ j

def Multiplies (s : Scalars O.ring U) (Z : operators O U) :=
  ∀ x : U, Z.val x = AddMonoid.End.mulLeft (germ O.ring.obj U x.val x.property s)

include h in
lemma coords (j : Fin n) :
    ∃ (z : Scalars O.ring U) (Z : filtration O U 0), (∀ x : U, O.eval U z x = e.val x.val j) ∧
      Multiplies O z Z.val ∧ ∀ x ζ, symbol O e 0 Z.val x ζ = e.val x.val j := by
  obtain ⟨z,hz⟩ := Jets.holoLocal O e h (fun x : U => e.val x.val j) fun _ =>
    ⟨fun w => w j,Set.univ,isOpen_univ,trivial,
      (holomorphicIff isOpen_univ).mpr (by fun_prop),Eventually.of_forall fun _ _ => rfl⟩
  obtain ⟨Z,H,G⟩ := Symbols.scalarSym O e h z
  exact ⟨z,Z,congrFun hz,H,fun x ζ => (G x ζ).trans (congrFun hz x)⟩

lemma der_eval {i : Fin n} {P : filtration O U 1} (hp : Der O e i P)
    (s : Scalars O.ring U) (g : Cn n → ℂ) (hs : ∀ x : U, O.eval U s x = g (e.val x.val))
    (t : Scalars O.ring U) (ht : ∀ x : U, O.eval U t x = coordinateDeriv i g (e.val x.val))
    (x : U) :
    P.val.val x (germ O.ring.obj U x.val x.property s) =
      germ O.ring.obj U x.val x.property t := by
  obtain ⟨a,ha,H⟩ := hp.1
  obtain ⟨v,hv,G⟩ := ha (𝟙 U) s
  suffices v = t by subst v; exact hv x
  apply O.inj
  funext y
  let b : Indices n 1 := ⟨Pi.single i 1,by
    simp [GermSpec.below,Pi.single_apply]
    intro k
    split <;> decide⟩
  rw [G y g (Eventually.of_forall fun w hw => hs ⟨w,hw⟩),ht,Finset.sum_eq_single b]
  · rw [H,if_pos rfl,map_one,Pi.one_apply,one_mul]
    rw [show b.val = GermSeries.step i by ext k; simp [b,GermSeries.step,Pi.single_apply,eq_comm]]
    exact congrFun (Jets.oneStep i g) _
  · intro β _ ne
    rw [H,if_neg (fun eq => ne (Subtype.ext eq)),map_zero,Pi.zero_apply,zero_mul]
  · simp

lemma kills_one {i : Fin n} {P : filtration O U 1} (hp : Der O e i P) (x : U) :
    P.val.val x 1 = 0 := by
  have h := der_eval O e hp 1 (fun _ => 1) (by simp) 0
    (by simp [coordinateDeriv]) x
  rwa [map_one,map_zero] at h

lemma comm_coord {i j : Fin n} {P : filtration O U 1} (hp : Der O e i P)
    {z : Scalars O.ring U} {Z : filtration O U 0} (hz : ∀ x : U, O.eval U z x = e.val x.val j)
    (hm : Multiplies O z Z.val) :
    P.val*Z.val-Z.val*P.val = if j = i then 1 else 0 := by
  let t : Scalars O.ring U := if j = i then 1 else 0
  have ht (y : U) : O.eval U t y = coordinateDeriv i (fun w : Cn n => w j) (e.val y.val) := by
    erw [Power.coord (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) j).hasFDerivAt]
    by_cases H : j = i <;> simp [t,Pi.single_apply,H]
  apply Subtype.ext
  funext x
  have H : (P.val*Z.val-Z.val*P.val).val x ∈ OperatorSpec.below 1 :=
    (Symbols.orderDrop O U 1 0 P Z).1 x
  apply AddMonoidHom.ext
  intro a
  refine (Symbols.scalarAction _ H a).trans ?_
  change a * (P.val.val x (Z.val.val x 1) - Z.val.val x (P.val.val x 1)) = _
  rw [kills_one O e hp,map_zero,sub_zero,hm]
  change a * P.val.val x (germ O.ring.obj U x.val x.property z * 1) = _
  rw [mul_one,der_eval O e hp z _ hz t ht]
  unfold t
  split <;> simp <;> rfl

include h in
lemma flat_base {i : Fin n} {P : filtration O U 1} (hp : Der O e i P)
    (x : U) (ζ : Cn n) (j : Fin n) : baseDiff e (symbol O e 1 P.val) x ζ j = 0 := by
  classical
  unfold baseDiff
  apply Eq.trans (Power.coord _ _)
  · exact (show (0 : Cn n →L[ℂ] ℂ) (Pi.single j 1) = 0 from rfl)
  apply (hasFDerivAt_const (ζ i) (e.val x.val) (𝕜 := ℂ)).congr_of_eventuallyEq
  have hx := h x.property
  have t := e.val.continuousAt_symm (e.val.map_source hx)
  have m : ∀ᶠ w in 𝓝 (e.val x.val), e.val.symm w ∈ U :=
    t.eventually (U.isOpen.mem_nhds (by rw [e.val.left_inv hx]; exact x.property))
  filter_upwards [m] with w hw
  rw [dif_pos hw,hp.2]

include h in
lemma comm_der {i j : Fin n} {P Q : filtration O U 1} (hp : Der O e i P)
    (hq : Der O e j Q) : Commute P.val Q.val := by
  let T : filtration O U (↑(1:ℕ)) := ⟨_,(Symbols.orderDrop O U 1 1 P Q).1⟩
  have zero : symbol O e 1 T.val = 0 := by
    refine (Symbols.bracket O e U h 1 1 P Q).trans ?_
    funext x ζ
    simp [poisson,flat_base O e h hp,flat_base O e h hq]
  have t := (Symbols.symKernel O e h T).mp zero
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext x
  apply AddMonoidHom.ext
  intro a
  change T.val.val x a = 0
  rw [Symbols.scalarAction _ (t x)]
  change a * (P.val.val x (Q.val.val x 1) - Q.val.val x (P.val.val x 1)) = 0
  rw [kills_one O e hp,kills_one O e hq,map_zero,map_zero,sub_zero,mul_zero]


/-- A scalar non-zero-divisor can be cancelled from every iterated commutator bound. -/
lemma cancelBelow {R : Type u} [Ring R] (z : R) (nz : ∀ a, z*a=0 → a=0)
    (comm : ∀ a, z*a=a*z) (k : ℕ) (P : AddMonoid.End R)
    (H : AddMonoid.End.mulLeft z * P ∈ OperatorSpec.below k) : P ∈ OperatorSpec.below k := by
  induction k generalizing P with
  | zero =>
    change P = 0
    apply AddMonoidHom.ext
    intro a
    exact nz _ (DFunLike.congr_fun (show AddMonoid.End.mulLeft z * P = 0 from H) a)
  | succ k ih =>
    intro a
    apply ih
    have E : AddMonoid.End.mulLeft z * AddMonoid.End.mulLeft a =
        AddMonoid.End.mulLeft a * AddMonoid.End.mulLeft z := by
      apply AddMonoidHom.ext
      intro b
      change z*(a*b) = a*(z*b)
      rw [← mul_assoc,comm,mul_assoc]
    rw [mul_sub,← mul_assoc,← mul_assoc _ (AddMonoid.End.mulLeft a),E,mul_assoc _ _ P]
    exact H a

include h in
lemma nz_coord {j : Fin n} {z : Scalars O.ring U} (hz : ∀ x : U, O.eval U z x = e.val x.val j)
    (x : U) : Jets.E O e x.val (h x.property)
        (germ O.ring.obj U x.val x.property z) ≠ 0 := by
  obtain ⟨P,a,ha,ha',hs⟩ := Symbols.coordSym O e h j
  have hp : Der O e j P := ⟨⟨a,ha,ha'⟩,hs⟩
  have t (y : U) : O.eval U 1 y = coordinateDeriv j (fun w : Cn n => w j) (e.val y.val) := by
    erw [Power.coord (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) j).hasFDerivAt]
    simp
  have eq := der_eval O e hp z _ hz 1 t x
  intro bad
  have zero := (Jets.E O e x.val (h x.property)).injective
    (bad.trans (map_zero _).symm)
  rw [zero,map_zero,map_one] at eq
  have E := congrArg (Jets.E O e x.val (h x.property)) eq
  rw [map_zero,map_one] at E
  exact zero_ne_one E

include h in
lemma cancel_order {j : Fin n} {z : Scalars O.ring U} {Z : filtration O U 0}
    (hz : ∀ x : U, O.eval U z x = e.val x.val j) (hm : Multiplies O z Z.val)
    (x : U) (k : ℤ) (a : St O x.val) (ha : a ∈ (orderAt O x.val).F k)
    (hl : atPoint O x.val x.property Z.val * a ∈ (orderAt O x.val).F (k-1)) :
    a ∈ (orderAt O x.val).F (k-1) := by
  obtain ⟨V,hv,P,_,rfl⟩ := ha
  obtain ⟨W,hw,Q,hq,eq⟩ := hl
  let T := U ⊓ V
  have ht : x.val ∈ T := ⟨x.property,hv⟩
  let i := U.infLELeft V
  let l := U.infLERight V
  let R := restrictOp O i Z.val * restrictOp O l P
  have E : atPoint O x.val ht R = atPoint O x.val hw Q := by
    unfold R
    rw [map_mul]
    exact (congrArg₂ (· * ·) ((operatorPresheaf O).germ_res_apply i x.val ht Z.val)
      ((operatorPresheaf O).germ_res_apply l x.val ht P)).trans eq.symm
  obtain ⟨S,hs,f,g,H⟩ := (operatorPresheaf O).germ_eq x.val ht hw R Q E
  refine ⟨S,hs,restrictOp O (f ≫ l) P,?_,
    (operatorPresheaf O).germ_res_apply (f ≫ l) x.val hs P⟩
  intro y
  let w := i (f y)
  let D := Jets.E O e w.val (h w.property)
  let b := germ O.ring.obj U w.val w.property z
  have A : R.val (f y) ∈ OperatorSpec.below (k-1+1).toNat := by
    change (restrictOp O f R).val y ∈ _
    change restrictOp O f R = restrictOp O g Q at H
    rw [H]
    exact hq (g y)
  change Z.val.val w * P.val (l (f y)) ∈ _ at A
  rw [hm] at A
  exact cancelBelow b (fun a e' => D.injective (by
    have t := congrArg D e'
    rw [map_mul,map_zero] at t
    rw [map_zero]
    exact (mul_eq_zero.mp t).resolve_left (nz_coord O e h hz w)))
    (fun a => D.injective (by rw [map_mul,map_mul,mul_comm])) _ _ A

lemma z_regular {z : D} (hz : z ∈ B.F 0)
    (hc : ∀ k a, a ∈ B.F k → z*a ∈ B.F (k-1) → a ∈ B.F (k-1))
    (y : Gr B) (hy : top B 0 z * y = 0) : y = 0 := by
  change y ∈ (⊥ : Ideal (Gr B))
  apply parts
  intro k
  obtain ⟨a,ha,e⟩ := liftPart B k y
  rw [← e]
  apply (top_zero_iff ha).mpr
  apply hc k a ha
  have t := B.mul hz ha
  rw [zero_add] at t
  apply (top_zero_iff t).mp
  have g := B.drop k.toNat 0 a z (by
    apply B.mono _ ha
    omega) (by simpa using hz)
  by_cases neg : k < 0
  · simp [B.low k neg a ha]
  rw [Nat.cast_zero,add_zero,Int.toNat_of_nonneg (by omega)] at g
  have m := B.mul ha hz
  rw [add_zero] at m
  have E := (top_zero_iff ((B.F k).sub_mem m t)).mpr g
  rw [top_sub m t] at E
  have p := proj_mul (d:=0) (B:=B) (b:=z) (by simpa using hz) k y
  have q := mult ha (d:=0) (b:=z) (by simpa using hz)
  rw [Nat.cast_zero,sub_zero,hy] at p
  rw [Nat.cast_zero,add_zero,e,← p] at q
  rw [← sub_eq_zero.mp E,q]
  exact (goodBase B).pzero k


include h in
lemma inv_scalar {z : Scalars O.ring U} {Z : operators O U}
    (hm : Multiplies O z Z) (x : U) (nz : O.eval U z x ≠ 0) :
    ∃ b ∈ (orderAt O x.val).F 0, atPoint O x.val x.property Z * b = 1 ∧
      b * atPoint O x.val x.property Z = 1 := by
  let E := Jets.E O e x.val (h x.property)
  let a := germ O.ring.obj U x.val x.property z
  have unit : IsUnit (E a) := (germUnit _).mpr (by
    change Jets.ev O e x.val (h x.property) a ≠ 0
    exact (Jets.evalG O e z x.val x.property (h x.property)).symm ▸ nz)
  obtain ⟨u,hu⟩ := unit
  obtain ⟨V,hv,hx,s,hs⟩ := exists_le_germ_eq O.ring.obj (E.symm (↑u⁻¹)) x.property
  let i : V ⟶ U := homOfLE hv
  let t := O.ring.obj.map i.op z
  have eq : germ O.ring.obj V x.val hx (t*s) = germ O.ring.obj V x.val hx 1 := by
    rw [map_mul,map_one,hs]
    unfold t
    rw [germ_res_apply]
    apply E.injective
    rw [map_mul,map_one,RingEquiv.apply_symm_apply,show E (germ O.ring.obj U _ _ z) = ↑u from hu.symm]
    exact u.mul_inv
  obtain ⟨W,hw,f,g,H⟩ := germ_eq O.ring.obj x.val hx hx (t*s) 1 eq
  rw [map_mul,map_one] at H
  let r := O.ring.obj.map f.op s
  obtain ⟨Q,hQ,_⟩ := Symbols.scalarSym O e ((leOfHom f).trans (hv.trans h)) r
  let l := f ≫ i
  let P := restrictOp O l Z
  have hp (y : W) : P.val y = AddMonoid.End.mulLeft
      (germ O.ring.obj W y.val y.property (O.ring.obj.map f.op t)) := by
    unfold t
    rw [germ_res_apply,germ_res_apply]
    exact hm (l y)
  have prod (y : W) (b : OperatorSpec.Germ O y.val) :
      P.val y (Q.val.val y b) = b ∧ Q.val.val y (P.val y b) = b := by
    rw [hp,hQ]
    let c := germ O.ring.obj W y.val y.property (O.ring.obj.map f.op t)
    let d := germ O.ring.obj W y.val y.property r
    change c*(d*b) = b ∧ d*(c*b) = b
    have cc : c*d = 1 := by
      unfold c d r
      rw [← map_mul,H,map_one]
    have dc : d*c = c*d := by
      apply (Jets.E O e y.val (h (l y).property)).injective
      rw [map_mul,map_mul,mul_comm]
    rw [← mul_assoc,← mul_assoc,dc,cc,one_mul]
    exact ⟨rfl,rfl⟩
  have p : P*Q.val = 1 := Subtype.ext (funext fun y => AddMonoidHom.ext fun b => (prod y b).1)
  have q : Q.val*P = 1 := Subtype.ext (funext fun y => AddMonoidHom.ext fun b => (prod y b).2)
  have aeq : atPoint O x.val hw P = atPoint O x.val x.property Z :=
    (operatorPresheaf O).germ_res_apply l x.val hw Z
  refine ⟨atPoint O x.val hw Q.val,⟨W,hw,Q.val,Q.property,rfl⟩,?_⟩
  rw [← aeq,← map_mul,← map_mul,p,q,map_one]
  exact ⟨rfl,rfl⟩

lemma top_nat (B : Order D) (m : ℕ) :
    (m : D) ∈ B.F 0 ∧ top B 0 (m:D) = m := by
  have h : top B 0 1 = 1 := by
    obtain ⟨p,hp,e⟩ := rep B.unit
    have a : p = 1 := Subtype.ext (by simpa using hp)
    rw [e,a,map_one]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,Nat.cast_succ]
    have t : top B 0 ((m:D)+1) = top B 0 m + top B 0 1 := (goodBase B).add ih.1 B.unit
    exact ⟨(B.F _).add_mem ih.1 B.unit,by rw [t,h,ih.2]⟩

include h in
lemma units (x : U) (m : ℕ) : IsUnit (↑(m+1:ℕ) : Gr (orderAt O x.val)) := by
  have hm (k : ℕ) : Multiplies O (U:=U) (↑k) (↑k) := by
    intro y
    rw [map_natCast]
    apply AddMonoidHom.ext
    intro b
    change (↑k : operators O U).val y b = (k : OperatorSpec.Germ O y.val)*b
    induction k with
    | zero => rw [Nat.cast_zero,Nat.cast_zero,zero_mul]; rfl
    | succ k ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul]
      exact congrArg (· + b) ih
  obtain ⟨b,hb,_,eq⟩ := inv_scalar O e h (hm (m+1)) x (by
    rw [map_natCast,Pi.natCast_apply]
    exact_mod_cast Nat.succ_ne_zero m)
  rw [map_natCast] at eq
  let B := orderAt O x.val
  have a := mult hb (d:=0) (b:=↑(m+1:ℕ)) (by simpa using (top_nat B (m+1)).1)
  rw [Nat.cast_zero,add_zero,eq,(top_nat B (m+1)).2] at a
  have one := (top_nat B 1).2
  rw [Nat.cast_one,Nat.cast_one] at one
  exact IsUnit.of_mul_eq_one _ (a.symm.trans one)


/-- Each prefix consists of the normal coordinate and distinct earlier tangential variables.
The empty prefix uses scalar cancellation, including when the chart dimension is one. -/
lemma family_regular (Z : D) (P : Fin n → D)
    (hz : Z ∈ B.F 0) (hp : ∀ j, P j ∈ B.F 1)
    (hc : ∀ k a, a ∈ B.F k → Z*a ∈ B.F (k-1) → a ∈ B.F (k-1))
    (hu : ∀ m : ℕ, IsUnit (↑(m+1 : ℕ) : Gr B))
    (hw : ∀ j, ∃ z ∈ B.F 0, Commute Z z ∧ P j*z-z*P j = 1 ∧
      ∀ i, i ≠ j → Commute (P i) z) :
    Koszul.regular (top B 0 Z :: (List.finRange n).map (fun i => top B 1 (P i))) := by
  intro l a t e y h
  cases l with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at e
    rw [← e.1] at h
    simp [Koszul.symbols] at h ⊢
    exact z_regular hz hc y h
  | cons q l =>
    simp only [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,eq⟩ := e
    obtain ⟨u,v,ev,rfl,f⟩ := List.map_eq_append_iff.mp eq
    cases v with
    | nil => simp at f
    | cons j v =>
      simp only [List.map_cons,List.cons.injEq] at f
      rw [← f.1] at h
      have nd := List.nodup_finRange n
      rw [ev,List.nodup_append] at nd
      obtain ⟨z,hm,c,d,g⟩ := hw j
      refine variable_regular hm (b:=P j) (hp j) d ?_ hu y h
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨0,Z,hz,c,rfl⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
      exact ⟨1,P i,hp i,g i (nd.2.2 i hi j (by simp)),rfl⟩


theorem divisorResolution : expected.{u} := by
  intro X A O n e U h
  obtain ⟨z,Z,hz,hm,hs⟩ := coords O e h 0
  have existsP (j : Fin n) : ∃ P : filtration O U 1, Der O e j.succ P := by
    obtain ⟨p,a,H,L,S⟩ := Symbols.coordSym O e h j.succ
    exact ⟨p,⟨a,H,L⟩,S⟩
  choose P hP using existsP
  have cz (j : Fin n) : Commute Z.val (P j).val := by
    apply Commute.symm
    apply sub_eq_zero.mp
    rw [comm_coord O e (hP j) hz hm,if_neg (Fin.succ_ne_zero j).symm]
  have cp (i j : Fin n) := comm_der O e h (hP i) (hP j)
  refine ⟨z,Z,P,hz,hm,hs,hP,cz,cp,?_⟩
  intro x
  let B := orderAt O x.val
  let g := atPoint O x.val x.property
  let s := generators O U Z P x
  have hZ : g Z.val ∈ B.F 0 := ⟨U,x.property,Z.val,Z.property,rfl⟩
  have hD (j : Fin n) : g (P j).val ∈ B.F 1 :=
    ⟨U,x.property,(P j).val,(P j).property,rfl⟩
  have mem (p : ℕ × St O x.val) (hp : p ∈ s) :
      p = (0,g Z.val) ∨ ∃ i, p = (1,g (P i).val) := by
    rcases List.mem_cons.mp hp with hp | hp
    · exact Or.inl hp
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hp
    exact Or.inr ⟨i,hi.symm⟩
  have ord (p) (hp : p ∈ s) : p.2 ∈ B.F p.1 := by
    rcases mem p hp with rfl | ⟨i,rfl⟩
    · exact hZ
    · exact hD i
  have comm (p) (hp : p ∈ s) (q) (hq : q ∈ s) : Commute p.2 q.2 := by
    rcases mem p hp with rfl | ⟨i,rfl⟩ <;> rcases mem q hq with rfl | ⟨j,rfl⟩
    · exact Commute.refl _
    · exact (cz j).map g
    · exact (cz i).symm.map g
    · exact (cp i j).map g
  have reg : Koszul.regular (syms B s) := by
    unfold s generators syms
    rw [List.map_cons,List.map_map]
    apply family_regular (B:=B) (g Z.val) (fun i => g (P i).val) hZ hD
      (cancel_order O e h hz hm x) (units O e h x)
    intro j
    obtain ⟨w,W,hw,mw,_⟩ := coords O e h j.succ
    refine ⟨g W.val,⟨U,x.property,W.val,W.property,rfl⟩,?_,?_,?_⟩
    · apply Commute.map
      exact sub_eq_zero.mp ((Symbols.orderDrop O U 0 0 Z W).2 rfl)
    · rw [← map_mul,← map_mul,← map_sub,comm_coord O e (hP j) hw mw,if_pos rfl,map_one]
    · intro i ne
      apply Commute.map
      apply sub_eq_zero.mp
      rw [comm_coord O e (hP i) hw mw,if_neg (fun eq => ne (Fin.succ_injective _ eq.symm))]
  have res := resolve B s ord comm reg
  refine ⟨B,fun _ _ => Iff.rfl,reg,res,?_⟩
  intro off
  obtain ⟨b,_,l,r⟩ := inv_scalar O e h hm x (by rw [hz]; exact off)
  refine ⟨⟨⟨g Z.val,b,l,r⟩,rfl⟩,contraction res ?_⟩
  have hgen : g Z.val ∈ leftIdeal s :=
    Submodule.subset_span ⟨⟨(0,g Z.val),List.mem_cons_self⟩,rfl⟩
  exact r ▸ (show b * atPoint O x.val x.property Z.val ∈ leftIdeal s from
    (leftIdeal s).smul_mem b hgen)

end JointExpansions.AN19.Divisor


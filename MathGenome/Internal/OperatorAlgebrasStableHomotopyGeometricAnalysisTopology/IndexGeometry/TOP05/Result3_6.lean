import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_A1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_3

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.PeriodicTheory
open BundleKSpec (reduced suspended reducedKU pairSpace rankAt)
open Products ProductSpec RelativeSequence PeriodicSpec
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

lemma valid (q : ℤ) : Valid q q.natAbs := by unfold Valid; omega
lemma plusTwo {q n} (v : Valid q n) : Valid q (n+2) := by unfold Valid at *; omega
lemma shiftValid {q n} (v : Valid (q+1) n) : Valid q (n+1) := by unfold Valid at *; omega
lemma plusValid {q r n m} (v : Valid q n) (w : Valid r m) : Valid (q+r) (n+m) := by
  unfold Valid at *; omega

abbrev low (q : ℤ) := (q%2).toNat
lemma lowValid (q : ℤ) : Valid q (low q) := by unfold Valid low; omega

/-- A quantity unchanged by a two-step transition is determined by its value in degree zero or one. -/
lemma constant {A : Sort _} (q : ℤ) (f : ∀ n, Valid q n → A)
    (step : ∀ n v, f (n+2) (plusTwo v) = f n v) (n : ℕ) (v : Valid q n) :
    f n v = f (low q) (lowValid q) := by
  by_cases small : n < 2
  · have e : n = low q := by unfold low Valid at *; omega
    subst n; rfl
  · obtain ⟨n,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    have w : Valid q n := by unfold Valid at *; omega
    exact (step n w).trans (constant q f step n w)

/-- Undo Bott multiplication until reaching the least nonnegative representative. -/
def down (b : Raise) (X : B) (h : Nice X) (q : ℤ) :
    ∀ n, Valid q n → G n X ≃+ G (low q) X
  | 0, v => by rw [show low q = 0 by unfold Valid low at *; omega]
  | 1, v => by rw [show low q = 1 by unfold Valid low at *; omega]
  | n+2, v => (b X h n).symm.trans (down b X h q n (by unfold Valid at *; omega))

/-- Pass through the least representative to reach the prescribed absolute-value suspension. -/
def charts (b : Raise) : Chart := fun X h q n v =>
  (down b X h q n v).trans (down b X h q q.natAbs (valid q)).symm

lemma norm (b : Raise) (X : B) h (q : ℤ) v :
    charts b X h q q.natAbs v = AddEquiv.refl _ := by
  apply AddEquiv.ext; intro x
  exact (down b X h q q.natAbs v).symm_apply_apply x

lemma transition (b : Raise) X h q n v w z :
    charts b X h q (n+2) w (b X h n z) = charts b X h q n v z := by
  simp only [charts, down, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

variable (b : Raise)
def shiftAt (q : ℤ) (X : B) (h : Nice X) (k : Nice (suspension X)) n (v : Valid (q+1) n) :
    H q X ≃+ H (q+1) (suspension X) :=
  (charts b X h q (n+1) (shiftValid v)).symm.trans (charts b (suspension X) k (q+1) n v)

def shifts (hs : ∀ X, Nice X → Nice (suspension X)) : Shift := fun q X h =>
  shiftAt b q X h (hs X h) _ (lowValid _)

lemma shifts_apply (hs : ∀ X, Nice X → Nice (suspension X))
    (it : ∀ X h k n, b X h (n+1) = b (suspension X) k n)
    q X h k n v w z :
    shifts b hs q X h (charts b X h q (n+1) v z) =
    charts b (suspension X) k (q+1) n w z := by
  have a := constant (q+1) (shiftAt b q X h k) (by
    intro i u
    apply AddEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := (charts b X h q (i+1) (shiftValid u)).surjective x
    conv_lhs => arg 2; rw [← transition b X h q (i+1) (shiftValid u) (plusTwo (shiftValid u)) y]
    simp only [shiftAt, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    rw [it X h k]
    exact transition b _ k _ i u (plusTwo u) y) n w
  unfold shifts
  rw [← a]
  exact congrArg (charts b _ k _ n w) (AddEquiv.symm_apply_apply _ _)

lemma sign_valid {q u i j} (v : Valid q i) (w : Valid u j) :
    sign i j = (-1 : ℤ)^(q*u).natAbs := by
  have parity (a : ℤ) (i : ℕ) (h : Valid a i) : i % 2 = a.natAbs % 2 := by
    unfold Valid at h; omega
  have pow (k : ℕ) : (-1 : ℤ)^k = (-1 : ℤ)^(k%2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2,pow_add,pow_mul]
    norm_num
  unfold sign
  rw [pow, pow (q*u).natAbs,Int.natAbs_mul,Nat.mul_mod,parity q i v,parity u j w,← Nat.mul_mod]

section
variable (h : PairNice) (e : Compare.{0}) (r : ProductSpec.Pull.{0}) (m : Product.{0})
local notation "ex" => Products.ext e r m

def multAt (P Q : Pair.{0}) q u i (v : Valid q i) j (w : Valid u j)
    (x : H q (space P)) (y : H u (space Q)) :=
  charts b _ (h (prod P Q)) _ _ (plusValid v w)
    (ex P Q i j ((charts b _ (h P) q i v).symm x) ((charts b _ (h Q) u j w).symm y))

def Compatible : Prop :=
  ∀ P Q q u i j (v : Valid q i) (w : Valid u j) x y,
    charts b _ (h (prod P Q)) _ _ (plusValid (plusTwo v) w)
      (ex P Q (i+2) j (b _ (h P) i x) y) =
    charts b _ (h (prod P Q)) _ _ (plusValid v w) (ex P Q i j x y)

lemma mult_left (hc : Compatible b h e r m) P Q q u i (v : Valid q i) j (w : Valid u j) :
    multAt b h e r m P Q q u (i+2) (plusTwo v) j w = multAt b h e r m P Q q u i v j w := by
  funext x y
  obtain ⟨z,rfl⟩ := (charts b _ (h P) _ _ v).surjective x
  unfold multAt
  conv_lhs => rw [← transition b _ (h P) q i v (plusTwo v) z]
  simp only [AddEquiv.symm_apply_apply]
  exact hc _ _ _ _ i j v w _ _

lemma chart_cast (X : B) k q i j (a : i = j) v w (x : G i X) :
    charts b X k q j w (a ▸ x) = charts b X k q i v x := by subst j; rfl

def ChartPull : Prop :=
  ∀ P Q q i (v : Valid q i) f l x,
    charts b _ (h P) _ _ v (Products.pull e r P Q i f l x) =
      Products.pull e r P Q q.natAbs f l (charts b _ (h Q) _ _ v x)

lemma mult_swap {t} (hg : Graded e r m t) (hp : ChartPull b h e r)
    P Q q u i (v : Valid q i) j (w : Valid u j) x y :
    multAt b h e r m P Q q u i v j w x y =
    (-1 : ℤ)^(q*u).natAbs • Products.pull e r (prod P Q) (prod Q P) (q+u).natAbs
      ⟨Prod.swap,continuous_swap⟩ (fun _ a => Or.symm a)
      (charts b _ (h (prod Q P)) (q+u) (j+i) (by unfold Valid at *; omega)
        (ex Q P j i ((charts b _ (h Q) u j w).symm y) ((charts b _ (h P) q i v).symm x))) := by
  let a := (charts b _ (h P) q i v).symm x
  let d := (charts b _ (h Q) u j w).symm y
  have V : Valid (q+u) (j+i) := by unfold Valid at *; omega
  have E := congrArg (charts b _ (h (prod P Q)) _ _ V) (hg.swap P Q i j a d)
  rw [map_zsmul,hp,sign_valid v w] at E
  exact (chart_cast b _ (h _) _ _ _ (Nat.add_comm i j) (plusValid v w) V _).symm.trans E

def changeDegree (X : B) {q u : ℤ} (a : q = u) (z : H q X) : H u X := a ▸ z

lemma change_chart X k q u (a : q = u) i v w z :
    charts b X k u i w z = changeDegree X a (charts b X k q i v z) := by subst u; rfl

lemma mult_right {t} (hg : Graded e r m t) (hp : ChartPull b h e r)
    (hc : Compatible b h e r m) P Q q u i (v : Valid q i) j (w : Valid u j) :
    multAt b h e r m P Q q u i v (j+2) (plusTwo w) = multAt b h e r m P Q q u i v j w := by
  funext x y
  rw [mult_swap b h e r m hg hp, mult_swap b h e r m hg hp P Q q u i v j w,
    change_chart b _ (h (prod Q P)) _ _ (add_comm u q) _ (plusValid (plusTwo w) v),
    change_chart b _ (h (prod Q P)) _ _ (add_comm u q) _ (plusValid w v)]
  exact congrArg (fun z => (-1 : ℤ)^(q*u).natAbs • Products.pull e r (prod P Q) (prod Q P)
    (q+u).natAbs ⟨Prod.swap,continuous_swap⟩ (fun _ a => Or.symm a)
    (changeDegree _ (add_comm u q) z))
    (congrFun (congrFun (mult_left b h e r m hc Q P u q j w i v) y) x)

lemma mult_stage {t} (hg : Graded e r m t) (hp : ChartPull b h e r)
    (hc : Compatible b h e r m) P Q q u i j (v : Valid q i) (w : Valid u j)
    (l : Valid (q+u) (i+j)) x y :
    multAt b h e r m P Q q u _ (lowValid q) _ (lowValid u)
      (charts b _ (h P) _ _ v x) (charts b _ (h Q) _ _ w y) =
      charts b _ (h (prod P Q)) _ _ l (ex P Q i j x y) := by
  have left := constant q (fun n a => multAt b h e r m P Q q u n a _ (lowValid u))
    (fun n a => mult_left b h e r m hc _ _ _ _ n a _ _) i v
  have right := constant u (multAt b h e r m P Q q u i v)
    (mult_right b h e r m hg hp hc P Q q u i v) j w
  rw [← left,← right]
  simp only [multAt,AddEquiv.symm_apply_apply]

lemma multiply_all {t} (hg : Graded e r m t) (hp : ChartPull b h e r)
    (hc : Compatible b h e r m) : ExteriorLaw (charts b) h e r m := by
  refine ⟨(fun P Q q u => multAt b h e r m P Q q u _ (lowValid q) _ (lowValid u)),?_⟩
  intro P Q q u i j v w l x y
  refine ⟨sign_valid v w,?_⟩
  exact mult_stage b h e r m hg hp hc P Q q u i j v w l x y
end

section
variable {A D E A' D' E' : Type 1} [AddCommGroup A] [AddCommGroup D] [AddCommGroup E]
    [AddCommGroup A'] [AddCommGroup D'] [AddCommGroup E']

lemma transportExact {f : A →+ D} {g : D →+ E} {f' : A' →+ D'} {g' : D' →+ E'}
    (a : A ≃+ A') (d : D ≃+ D') (e : E ≃+ E')
    (hf : ∀ x, f' (a x) = d (f x)) (hg : ∀ x, g' (d x) = e (g x))
    (ex : Exact f g) : Exact f' g' := by
  intro x
  obtain ⟨x,rfl⟩ := d.surjective x
  rw [hg,map_eq_zero_iff _ e.injective,ex]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨a y,hf y⟩
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := a.surjective y
    exact ⟨y,d.injective ((hf y).symm.trans hy)⟩
end

variable {X Y Z : B}

lemma all_exact {f : BasedMap X Y} {g : BasedMap Y Z} (n : ℕ)
    (a : AllStages f g n) : KExact (sm f n) (sm g n) := by
  induction n generalizing X Y Z with
  | zero => exact a
  | succ n ih => exact ih (f := suspMap f) (g := suspMap g) a

lemma sm_comp (f : BasedMap X Y) (g : BasedMap Y Z) (n : ℕ) :
    sm (g.comp f) n = (sm g n).comp (sm f n) := by
  induction n generalizing X Y Z with
  | zero => rfl
  | succ n ih =>
    rw [sm,show suspMap (g.comp f) = (suspMap g).comp (suspMap f) by
      apply BasedMap.ext; rintro ⟨t,x⟩; rfl,ih]; rfl

lemma sm_id (X : B) (n : ℕ) : sm (.id X) n = .id _ := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [sm,show suspMap (.id X) = .id _ by apply BasedMap.ext; rintro ⟨t,x⟩; rfl]
    exact ih _

lemma sm_hom {f g : BasedMap X Y} (h : f.hom.HomotopicRel g.hom {X.point}) (n : ℕ) :
    (sm f n).hom.HomotopicRel (sm g n).hom {(suspended n X).point} := by
  induction n generalizing X Y with
  | zero => exact h
  | succ n ih =>
    apply ih (f := suspMap f) (g := suspMap g)
    obtain ⟨H⟩ := h
    let F : C(I × I × X,suspension Y) :=
      ⟨fun z => suspMk Y z.2.1 (H (z.1,z.2.2)),(continuous_suspMk Y).comp
        (continuous_snd.fst.prodMk (H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
    have base (s : I) (p : I × X) (hp : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point) :
        F (s,p) = (suspension Y).point := by
      apply suspMk_eq_point
      exact hp.imp_right (Or.imp_right fun e => (H.eq_fst s e).trans (by rw [e]; exact f.point_eq))
    let L := liftInterval (r := collapseRel (fun p : I × X =>
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point)) F
      (fun s a b e => (base s a e.1).trans (base s b e.2).symm)
    refine ⟨⟨⟨L,?_,?_⟩,?_⟩⟩
    · rintro ⟨t,x⟩; exact congrArg (suspMk Y t) (H.apply_zero x)
    · rintro ⟨t,x⟩; exact congrArg (suspMk Y t) (H.apply_one x)
    · rintro s _ (rfl : _ = (suspension X).point)
      exact (base s (0,X.point) (.inl rfl)).trans (suspMap f).point_eq.symm

lemma chart_natural (h : Nice X) (k : Nice Y) (q : ℤ) (r : ∀ n, G n Y →+ G n X)
    (hr : ∀ n z, r (n+2) (b Y k n z) = b X h n (r n z)) n (v : Valid q n) z :
    r q.natAbs (charts b Y k q n v z) = charts b X h q n v (r n z) := by
  let F := fun i (w : Valid q i) (x : H q Y) =>
    charts b X h q i w (r i ((charts b Y k q i w).symm x))
  have step (i w) : F (i+2) (plusTwo w) = F i w := by
    funext x
    obtain ⟨y,rfl⟩ := (charts b Y k q i w).surjective x
    unfold F
    conv_lhs => rw [← transition b Y k q i w (plusTwo w) y]
    simp only [AddEquiv.symm_apply_apply,hr]
    exact transition _ _ _ _ _ _ _ _
  have eq := congrFun ((constant q F step _ (valid q)).trans (constant q F step n v).symm)
    (charts b Y k q n v z)
  simp only [F,norm,AddEquiv.refl_apply,AddEquiv.symm_apply_apply] at eq; exact eq

lemma niceSusp (X : B) (h : Nice X) : Nice (suspension X) := by
  let := h.1
  let := h.2
  let A : Set (I × X) := {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point}
  have hc : IsClosed A := (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_fst continuous_const).union (isClosed_eq continuous_snd continuous_const))
  exact ⟨inferInstanceAs (CompactSpace (Quot (collapseRel (· ∈ A)))),Gluing.hausdorffQuot hc⟩

lemma niceN (h : Nice X) (n : ℕ) : Nice (suspended n X) := by
  induction n generalizing X with
  | zero => exact h
  | succ n ih => exact ih (niceSusp _ h)

lemma niceF (h : FiniteBased X) : Nice X := ⟨h.1,h.2.some.val.hausdorff⟩

section
open CofiberSpec (cls)
variable {J : Type} {A : J → B}

def joinWedge (f : ∀ i, BasedMap (A i) Y) : BasedMap (wedgeSpace A) Y := by
  let g : (PUnit ⊕ Σ i, A i) → Y := Sum.elim (fun _ => Y.point) (fun p => f p.1 p.2)
  have hg : Continuous g :=
    continuous_sumElim.2 ⟨continuous_const, continuous_sigma fun i => (f i).hom.continuous⟩
  have hr : ∀ a b, wedgeRel A a b → g a = g b := by
    rintro _ _ ⟨i, rfl, rfl⟩
    exact (f i).point_eq
  exact ⟨⟨Quot.lift g hr, continuous_quot_lift _ hg⟩, rfl⟩

lemma classWedge (A : J → B) (Y : B) :
    Function.Bijective (fun z => fun i => CofiberSpec.pull (wedgeInclusion A i) Y z) := by
  constructor
  · intro x y e
    obtain ⟨f,rfl⟩ := Quotient.exists_rep x
    obtain ⟨g,rfl⟩ := Quotient.exists_rep y
    have hi (i) : Nonempty ((f.comp (wedgeInclusion A i)).hom.HomotopyRel
        (g.comp (wedgeInclusion A i)).hom {(A i).point}) :=
      Quotient.exact (show cls (f.comp (wedgeInclusion A i)) =
        cls (g.comp (wedgeInclusion A i)) from congrFun e i)
    let W := based C(I,Y) (ContinuousMap.const I Y.point)
    let F (i) : BasedMap (A i) W := ⟨((hi i).some.toHomotopy.toContinuousMap.comp ⟨Prod.swap,continuous_swap⟩).curry, by
      apply ContinuousMap.ext; intro t
      exact ((hi i).some.eq_fst t (Set.mem_singleton _)).trans (f.comp (wedgeInclusion A i)).point_eq⟩
    let L : C(wedgeSpace A,C(I,Y)) := (joinWedge F).hom
    apply Quotient.sound
    change f.hom.HomotopicRel g.hom _
    refine ⟨⟨⟨L.uncurry.comp ⟨Prod.swap,continuous_swap⟩,?_,?_⟩,?_⟩⟩
    · rintro ⟨(_|⟨i,a⟩)⟩
      · exact f.point_eq.symm
      · exact (hi i).some.apply_zero a
    · rintro ⟨(_|⟨i,a⟩)⟩
      · exact g.point_eq.symm
      · exact (hi i).some.apply_one a
    · rintro t _ (rfl : _ = (wedgeSpace A).point); exact f.point_eq.symm
  · intro x
    choose f hf using fun i => Quotient.exists_rep (x i)
    exact ⟨cls (joinWedge f),funext fun i => hf i⟩
end

lemma bijCompare {U : Type*} {V : Type*} {W : Type*} {T : Type*} (a : U ≃ W) (d : V ≃ T) (f : U → V) (g : W → T)
    (eq : ∀ x, d (f x) = g (a x)) (hg : Function.Bijective g) : Function.Bijective f := by
  constructor
  · intro x y e
    apply a.injective; apply hg.1
    rw [← eq,← eq,e]
  · intro y
    obtain ⟨x,hx⟩ := hg.2 (d y)
    obtain ⟨z,rfl⟩ := a.surjective x
    exact ⟨z,d.injective ((eq z).trans hx)⟩

def rp (h : Nice X) (k : Nice Y) (f : BasedMap X Y) : G 0 Y →+ G 0 X :=
  letI := h.1
  letI := h.2
  letI := k.1
  letI := k.2
  reducedPull (A := X) (B := Y) f.hom f.point_eq

lemma rp_ind (h : Nice X) (k : Nice Y) (f : BasedMap X Y) : Induced f (rp h k f) := by
  let := h.1; let := h.2; let := k.1; let := k.2
  exact ⟨pb f.hom,pb_of _,fun _ => rfl⟩

lemma rp_unique (h : Nice X) (k : Nice Y) (f : BasedMap X Y) {r} (hr : Induced f r) :
    r = rp h k f := by
  let := h.1; let := h.2; let := k.1; let := k.2
  obtain ⟨p,hp,eq⟩ := hr
  have a := (BundleGroup.pull f.hom).unique hp (pb_of _)
  subst p
  exact AddMonoidHom.ext fun z => Subtype.ext (eq z)

lemma rp_id (h : Nice X) (x : G 0 X) : rp h h (.id _) x = x := by
  let := h.1; let := h.2
  exact Subtype.ext (pb_id (X := X) x.val)

lemma rp_comp (h : Nice X) (k : Nice Y) (l : Nice Z)
    (f : BasedMap X Y) (g : BasedMap Y Z) (z : G 0 Z) :
    rp h l (g.comp f) z = rp h k f (rp k l g z) := by
  let := h.1; let := h.2; let := k.1; let := k.2; let := l.1; let := l.2
  exact Subtype.ext (pb_comp f.hom g.hom z.val).symm

def atN (h : Nice X) (k : Nice Y) (f : BasedMap X Y) (n : ℕ) : G n Y →+ G n X :=
  rp (niceN h n) (niceN k n) (sm f n)

def maps : Pulls := fun q _ _ h k f => atN h k f q.natAbs

lemma maps_id (q : ℤ) X h z : maps q h h (.id X) z = z := by
  unfold maps atN
  rw [sm_id]
  exact rp_id _ _

lemma maps_comp (q : ℤ) h k l (f : BasedMap X Y) (g : BasedMap Y Z) z :
    maps q h l (g.comp f) z = maps q h k f (maps q k l g z) := by
  unfold maps atN
  rw [sm_comp]
  exact rp_comp _ _ _ _ _ _

lemma maps_hom (q : ℤ) h k (f g : BasedMap X Y) (e : f.hom.HomotopicRel g.hom {X.point}) :
    maps q h k f = maps q h k g := by
  have hX := niceN h q.natAbs
  have hY := niceN k q.natAbs
  let := hX.1; let := hX.2; let := hY.1; let := hY.2
  obtain ⟨a⟩ := sm_hom e q.natAbs
  have E := BundleGroup.homotopy _ _ _ _ ⟨a.toHomotopy⟩ (pb_of _) (pb_of _)
  exact AddMonoidHom.ext fun z => Subtype.ext (DFunLike.congr_fun E z.val)

lemma maps_excision (q : ℤ) h k (f : BasedMap X Y) (e : IsHomeomorph f.hom) :
    Function.Bijective (maps q h k f) := by
  let a := e.homeomorph
  let g : BasedMap Y X := ⟨⟨a.symm,a.symm.continuous⟩,a.symm_apply_eq.mpr f.point_eq.symm⟩
  have i : g.comp f = .id _ := BasedMap.ext a.symm_apply_apply
  have j : f.comp g = .id _ := BasedMap.ext a.apply_symm_apply
  exact Function.bijective_iff_has_inverse.mpr ⟨maps q k h g,
    fun z => by rw [← maps_comp,j,maps_id],fun z => by rw [← maps_comp,i,maps_id]⟩

def Commutes (b : Raise) : Prop :=
  ∀ {X Y : B} h k (f : BasedMap X Y) n z, atN h k f (n+2) (b Y k n z) =
    b X h n (atN h k f n z)

lemma maps_chart (a : Commutes b) q h k (f : BasedMap X Y) n v z :
    maps q h k f (charts b Y k q n v z) = charts b X h q n v (atN h k f n z) :=
  chart_natural b h k q (atN h k f) (a h k f) n v z

lemma exactN (h : Nice X) (k : Nice Y) (l : Nice Z) (f : BasedMap X Y) (g : BasedMap Y Z)
    (n : ℕ) (ex : AllStages f g n) : Exact (atN k l g n) (atN h k f n) := by
  obtain ⟨r,s,hr,hs,a⟩ := all_exact n ex
  rw [rp_unique (niceN h n) (niceN k n) _ hr,rp_unique (niceN k n) (niceN l n) _ hs] at a
  exact a

theorem nicePair : PairNice := fun _ => ⟨inferInstance,inferInstance⟩
open GluingSpec (collapse)
open BottProductSpec (wedge)
open ConnectiveK (sphereTwo sphereTwo_surj sphereTwo_boundary sphereTwo_fiber)
open BottSpec (S2 beta)
section
variable (X : B) [CompactSpace X] [T2Space X]
def pt : Pair.{0} := ⟨X,{X.point},isClosed_singleton⟩

lemma ptModel : Model (pt X) X (fun x => x) :=
  ⟨continuous_id,fun _ h => h,fun x => .inr ⟨x,rfl⟩,
   fun f _ h => ⟨f,fun _ => rfl,h _ rfl⟩⟩

def single (X : B) [CompactSpace X] [T2Space X] : G 0 X ≃+ Products.R (pt X) :=
  let e := modelEquiv (ptModel X)
  reducedEquiv (A := space (pt X)) (B := X) e.choose e.choose_spec.1

lemma single_val (z : G 0 X) : forgetR (pt X) (single X z) = z.val := by
  let e := modelEquiv (ptModel X)
  let a : C(space (pt X),X) := ⟨e.choose,e.choose.continuous⟩
  change pb (collapse (pt X).sub (pt X).closed) (pb a z.val) = _
  rw [pb_comp,show a.comp (collapse (pt X).sub (pt X).closed) = ContinuousMap.id X from
    ContinuousMap.ext e.choose_spec.2]; exact pb_id (X := X) z.val

lemma doubleModel : Model (cube (pt X) 2) (suspended 2 X)
    (fun z => suspMk _ (z.1 0) (suspMk X (z.1 1) z.2)) := by
  have m : Model (cube (pt X) 0) X (fun z => z.2) := by
    refine ⟨continuous_snd,?_,fun x => .inr ⟨(0,x),rfl⟩,?_⟩
    · rintro _ (⟨i,_⟩|h)
      · exact Fin.elim0 i
      exact h
    · intro Y _ f y hf
      refine ⟨⟨fun x => f (0,x),f.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_,
        hf _ (.inr rfl)⟩
      rintro ⟨a,x⟩
      rw [Subsingleton.elim a 0]; rfl
  exact modelStep _ 1 (modelStep _ 0 m)

lemma smashModel : Model (cube (pt X) 2) (space (wedge X.point))
    (fun z => collapse (wedge X.point).sub (wedge X.point).closed (z.2,sphereTwo z.1)) := by
  let P := wedge X.point
  let d : C((cube (pt X) 2).space,P.space) :=
    ⟨fun z => (z.2,sphereTwo z.1),continuous_snd.prodMk (sphereTwo.continuous.comp continuous_fst)⟩
  have sur : Function.Surjective d := by
    rintro ⟨x,y⟩; obtain ⟨v,rfl⟩ := sphereTwo_surj y; exact ⟨(v,x),rfl⟩
  have mem (z) : d z ∈ P.sub ↔ z ∈ (cube (pt X) 2).sub := by
    change z.2 = X.point ∨ sphereTwo z.1 = ∞ ↔ _
    rw [sphereTwo_boundary]; exact or_comm
  have M := spaceModel P
  refine ⟨M.cont.comp d.continuous,fun z h => M.base _ ((mem z).mpr h),?_,?_⟩
  · intro y
    rcases M.onto y with h|⟨z,rfl⟩
    · exact .inl h
    obtain ⟨a,rfl⟩ := sur z
    exact .inr ⟨a,rfl⟩
  · intro Y _ f y hf
    have hd : Topology.IsQuotientMap d := .of_surjective_continuous sur d.continuous
    have fac : Function.FactorsThrough f d := by
      rintro ⟨v,x⟩ ⟨w,z⟩ e
      have ex : x = z := congrArg Prod.fst e
      subst z
      have eq : sphereTwo v = sphereTwo w := congrArg Prod.snd e
      rcases sphereTwo_fiber _ _ eq with rfl|a
      · rfl
      exact (hf (v,x) (.inl ((sphereTwo_boundary v).mp a))).trans
        (hf (w,x) (.inl ((sphereTwo_boundary w).mp (eq.symm.trans a)))).symm
    choose j hj using sur
    have eg (x) : f (j (d x)) = f x := fac (hj _)
    let g : C(P.space,Y) := ⟨fun z => f (j z),hd.continuous_iff.mpr ((show (fun z => f (j z)) ∘ d = f from funext eg).symm ▸ f.continuous)⟩
    obtain ⟨l,hl,el⟩ := M.lift g y (by
      intro z hz; obtain ⟨x,rfl⟩ : ∃ x, d x = z := ⟨j z,hj z⟩
      exact (eg x).trans (hf _ ((mem x).mp hz)))
    exact ⟨l,fun x => (hl (d x)).trans (eg x),el⟩

/-- Both quotients collapse precisely the boundary of the square and the based axis. -/
lemma doubleIso :
    ∃ a : suspended 2 X ≃ₜ space (wedge X.point),
      a (suspended 2 X).point = (space (wedge X.point)).point ∧
      ∀ s u x, a (suspMk _ s (suspMk X u x)) =
        collapse (wedge X.point).sub (wedge X.point).closed (x,ConnectiveSpec.square s u) := by
  obtain ⟨f,hf,ef⟩ := modelEquiv (doubleModel X)
  obtain ⟨g,hg,eg⟩ := modelEquiv (smashModel X)
  refine ⟨f.symm.trans g,(congrArg g (f.symm_apply_eq.mpr hf.symm)).trans hg,?_⟩
  intro s u x
  let p : (cube (pt X) 2).space := (![s,u],x)
  exact (congrArg g (f.symm_apply_eq.mpr (ef p).symm)).trans (eg p)
end

section
variable (X : B) [CompactSpace X] [T2Space X]
def toSmash : G 0 X ≃+ Products.R (wedge X.point) :=
  ((BottProduct.bott times tensorRing).1 _ X.point (pb _) (pb _) (pb _)
    (pb_of _) (pb_of _) (pb_of _)).2.choose

lemma smash_val (z : G 0 X) :
    forgetR (wedge X.point) (toSmash X z) =
      times (X × S2) (pb ContinuousMap.fst z.val) (pb ContinuousMap.snd beta) :=
  ((BottProduct.bott times tensorRing).1 _ X.point (pb _) (pb _) (pb _)
    (pb_of _) (pb_of _) (pb_of _)).2.choose_spec z

lemma smash_inj : Function.Injective (forgetR (wedge X.point)) :=
  ((BottProduct.bott times tensorRing).1 _ X.point (pb _) (pb _) (pb _)
    (pb_of _) (pb_of _) (pb_of _)).1

def dbl : BasedMap (suspended 2 X) (space (wedge X.point)) :=
  ⟨⟨(doubleIso X).choose,(doubleIso X).choose.continuous⟩,(doubleIso X).choose_spec.1⟩

lemma dbl_eq (s u : I) (x : X) : dbl X (suspMk _ s (suspMk X u x)) =
    collapse (wedge X.point).sub (wedge X.point).closed (x,ConnectiveSpec.square s u) :=
  (doubleIso X).choose_spec.2 s u x

def up0 : G 0 X ≃+ G 2 X :=
  let h := niceN (X := X) ⟨inferInstance,inferInstance⟩ 2
  letI := h.1
  letI := h.2
  (toSmash X).trans (reducedEquiv (A := suspended 2 X) (B := space (wedge X.point))
    (doubleIso X).choose (doubleIso X).choose_spec.1)

lemma up0_val [CompactSpace (suspended 2 X)] [T2Space (suspended 2 X)] (z : G 0 X) :
    (up0 X z).val = pb (dbl X).hom (toSmash X z).val := rfl

lemma up0_bott : BottStep times X (up0 X) := by
  have h := niceN (X := X) ⟨inferInstance,inferInstance⟩ 2
  let := h.1; let := h.2
  refine ⟨(doubleIso X).choose,(doubleIso X).choose_spec.1,(doubleIso X).choose_spec.2,?_⟩
  intro p l r k hp hl hr hk z
  refine ⟨toSmash X z,?_,?_⟩
  · have e := (BundleGroup.pull (dbl X).hom).unique hp (pb_of _)
    subst p; rfl
  · have el := (BundleGroup.pull (ContinuousMap.fst : C(X × S2,X))).unique hl (pb_of _)
    have er := (BundleGroup.pull (ContinuousMap.snd : C(X × S2,S2))).unique hr (pb_of _)
    have ek := (BundleGroup.pull (collapse (wedge X.point).sub (wedge X.point).closed)).unique hk (pb_of _)
    subst l r k
    exact smash_val X z
end


def move {X Y : B} (e : X = Y) : BasedMap X Y := by subst Y; exact .id _

def transfer {X Y : B} (e : X = Y) : G 0 Y ≃+ G 0 X := by subst Y; exact .refl _

lemma transfer_eq (h : Nice X) (k : Nice Y) (e : X = Y) (x : G 0 Y) :
    transfer e x = rp h k (move e) x := by subst Y; exact (rp_id h x).symm

lemma outer (n : ℕ) (X : B) : suspended (n+1) X = suspension (suspended n X) :=
  Function.iterate_succ_apply' suspension n X

lemma twice (n : ℕ) (X : B) : suspended (n+2) X = suspended 2 (suspended n X) :=
  (outer _ X).trans (congrArg suspension (outer _ X))

def raise : Raise := fun X h n =>
  letI := (niceN h n).1
  letI := (niceN h n).2
  (up0 (suspended n X)).trans (transfer (twice n X))

lemma iter (X : B) h k n : raise X h (n+1) = raise (suspension X) k n := rfl

lemma first (X : B) [CompactSpace X] [T2Space X] h : raise X h 0 = up0 X := rfl

lemma map_insert (X : B) (n : ℕ) (v : Cube (n+1)) x :
    move (outer n X) (insert X (n+1) v x) =
      suspMk _ (v 0) (insert X n (Fin.tail v) x) := by
  simp only [Products.insert]
  exact (show ∀ {U V : B} (a : U = V) (y : V),
    move a (Eq.mpr (congrArg (fun T : B => (T : Type)) a) y) = y by
      intro U V a; subst V; exact fun _ => rfl) (outer n X) _

lemma move_trans {U V W : B} (a : U = V) (d : V = W) (x : U) :
    move (a.trans d) x = move d (move a x) := by subst V W; rfl
lemma move_sus {U V : B} (a : U = V) (t : I) (x : U) :
    move (congrArg suspension a) (suspMk _ t x) = suspMk _ t (move a x) := by subst V; rfl

lemma twice_insert (X : B) (n : ℕ) (v : Cube (n+2)) x :
    move (twice n X) (insert X (n+2) v x) =
      suspMk _ (v 0) (suspMk _ (v 1) (insert X n (Fin.tail (Fin.tail v)) x)) := by
  erw [move_trans (outer (n+1) X) (congrArg suspension (outer n X)),map_insert,move_sus,map_insert]
  rfl
  exact outer _ _

section
variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
def axesMap (f : BasedMap X Y) : BasedMap (space (wedge X.point)) (space (wedge Y.point)) := by
  let g := (collapse (wedge Y.point).sub (wedge Y.point).closed).comp
    (f.hom.prodMap (ContinuousMap.id S2))
  have a := (spaceModel (wedge X.point)).lift g (space (wedge Y.point)).point (by
    intro x h
    apply (spaceModel (wedge Y.point)).base
    exact Or.imp (fun e => (congrArg f e).trans f.point_eq) id h)
  exact ⟨a.choose,a.choose_spec.2⟩

lemma axes_eq (f : BasedMap X Y) (x : X) (s : S2) :
    axesMap f (collapse (wedge X.point).sub (wedge X.point).closed (x,s)) =
    collapse (wedge Y.point).sub (wedge Y.point).closed (f x,s) := by
  unfold axesMap
  dsimp only
  exact Classical.choose_spec (show ∃ l : C(space (wedge X.point),space (wedge Y.point)),
    (∀ z : X × S2, l (collapse (wedge X.point).sub (wedge X.point).closed z) =
      collapse (wedge Y.point).sub (wedge Y.point).closed (f z.1,z.2)) ∧
    l (space (wedge X.point)).point = (space (wedge Y.point)).point from by
      exact (spaceModel (wedge X.point)).lift
        ((collapse (wedge Y.point).sub (wedge Y.point).closed).comp
          (f.hom.prodMap (ContinuousMap.id S2))) _ (fun z h =>
            (spaceModel _).base _ (Or.imp (fun e => (congrArg f e).trans f.point_eq) id h))) |>.1 (x,s)

lemma axes_nat (h : Nice X) (k : Nice Y) (f : BasedMap X Y) (z : G 0 Y) :
    rp (nicePair _) (nicePair _) (axesMap f) (toSmash Y z) = toSmash X (rp h k f z) := by
  apply smash_inj
  let d := f.hom.prodMap (ContinuousMap.id S2)
  have eq : (axesMap f).hom.comp (collapse (wedge X.point).sub (wedge X.point).closed) =
      (collapse (wedge Y.point).sub (wedge Y.point).closed).comp d :=
    ContinuousMap.ext fun p => axes_eq f p.1 p.2
  change pb _ (pb (axesMap f).hom (toSmash Y z).val) = _
  rw [pb_comp,eq,← pb_comp]
  change pb d (forgetR (wedge Y.point) (toSmash Y z)) = _
  rw [smash_val,smash_val,(tensorRing.natural d _ (pb_of d)).2,pb_comp,pb_comp]
  change _ = times _ (pb ContinuousMap.fst (pb f.hom z.val)) _
  rw [pb_comp]; rfl

lemma dbl_nat (f : BasedMap X Y) :
    (dbl Y).comp (sm f 2) = (axesMap f).comp (dbl X) := by
  apply BasedMap.ext
  rintro ⟨t,⟨s,x⟩⟩
  change dbl Y (suspMk _ t (suspMk Y s (f x))) = axesMap f (dbl X (suspMk _ t (suspMk X s x)))
  rw [dbl_eq,dbl_eq,axes_eq]
end

lemma commutes : Commutes raise := by
  intro X Y h k f n z
  induction n generalizing X Y with
  | zero =>
    let := h.1; let := h.2; let := k.1; let := k.2
    change rp (niceN h 2) (niceN k 2) (sm f 2)
      (rp (niceN k 2) (nicePair _) (dbl Y) (toSmash Y z)) =
      rp (niceN h 2) (nicePair _) (dbl X) (toSmash X (rp h k f z))
    rw [← axes_nat,← rp_comp,← rp_comp,dbl_nat]
  | succ n ih => exact ih (niceSusp _ h) (niceSusp _ k) (suspMap f) z

open ProductOperator
abbrev sphereB := based S2 ∞
instance : CompactSpace sphereB := inferInstanceAs (CompactSpace S2)
instance : T2Space sphereB := inferInstanceAs (T2Space S2)
abbrev S := pt sphereB
def hopf : Products.R S := single sphereB ⟨beta,ConnectiveK.beta_reduced⟩

lemma smash_box (X : B) [CompactSpace X] [T2Space X] (x : G 0 X) :
    toSmash X x = boxK (pt X) S (single X x) hopf := by
  apply smash_inj
  rw [smash_val]
  change _ = forgetR (prod (pt X) (pt sphereB)) (boxK _ _ _ _)
  rw [forget_mul,single_val,hopf,single_val]
  erw [times_eq,cross_nat,pb_comp]
  exact pb_id (X := X × S2) _

instance suspCompact (P : Pair.{0}) (n : ℕ) : CompactSpace (suspended n (space P)) :=
  (niceN (nicePair P) n).1
instance suspT2 (P : Pair.{0}) (n : ℕ) : T2Space (suspended n (space P)) :=
  (niceN (nicePair P) n).2

def coordMap (P : Pair.{0}) (n : ℕ) :
    BasedMap (space (cube P n)) (suspended n (space P)) :=
  let e := (comparison P n).2
  ⟨⟨e.choose,e.choose.continuous⟩,e.choose_spec.choose_spec.1⟩

lemma coordMap_eq (P : Pair.{0}) n v x :
    coordMap P n (collapse (cube P n).sub (cube P n).closed (v,x)) =
      insert (space P) n v (collapse P.sub P.closed x) :=
  (comparison P n).2.choose_spec.choose_spec.2.1 v x

lemma coord_val (P : Pair.{0}) n (x : D P n) :
    (coordK P n x).val = pb (coordMap P n).hom x.val := by
  let e := (comparison P n).2
  let p := e.choose_spec.choose
  obtain ⟨_,_,hp,graph⟩ := e.choose_spec.choose_spec
  have eq : pb (coordMap P n).hom = p := (BundleGroup.pull _).unique (pb_of _) hp
  rw [eq]
  obtain ⟨a,ha⟩ : ∃ a, compareK P n x = RelativeKSpec.mk a := by
    obtain ⟨a⟩ := compareK P n x
    exact ⟨a,rfl⟩
  obtain ⟨G,r,d,v⟩ := (graph x a).mp ha
  change (idx _ (compareK P n x)).val = _
  rw [ha,Gluing.Classification.value (idx_graph _ a) d]
  exact v.symm

def ins (P : Pair.{0}) (n : ℕ) :
    C((cube P n).space,suspended n (space P)) := ⟨_,(cubeModel P n).cont⟩

lemma ins_sub (P : Pair.{0}) (n : ℕ) :
    Set.MapsTo (ins P n) (cube P n).sub (pt (suspended n (space P))).sub :=
  fun _ h => (cubeModel P n).base _ h

lemma coord_res (P : Pair.{0}) n (x : D P n) :
    coordK P n x = res _ _ (ins P n) (ins_sub P n) (single (suspended n (space P)) x) := by
  let Y := suspended n (space P)
  let T := pt Y
  let f := collapse T.sub T.closed
  let g := f.comp (coordMap P n).hom
  have eq (z : (cube P n).space) : f (ins P n z) =
      g (collapse (cube P n).sub (cube P n).closed z) :=
    congrArg f (coordMap_eq P n z.1 z.2).symm
  have base : (space T).point = g (space (cube P n)).point :=
    ((spaceModel T).base _ (show coordMap P n (space (cube P n)).point = Y.point from
      (coordMap P n).point_eq)).symm
  apply Subtype.ext
  rw [coord_val,res_val _ _ _ _ g eq base]
  unfold g
  rw [← pb_comp]
  exact congrArg (pb (coordMap P n).hom) (single_val Y x).symm

def front (P : Pair.{0}) (n : ℕ) :
    C((cube P (n+2)).space,(prod S (cube P n)).space) :=
  ⟨fun z => (sphereTwo ![z.1 0,z.1 1],Fin.tail (Fin.tail z.1),z.2),
    (sphereTwo.continuous.comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)).prodMk
      ((continuous_pi fun i => (continuous_apply i.succ.succ).comp continuous_fst).prodMk continuous_snd)⟩

lemma front_sub (P : Pair.{0}) (n : ℕ) :
    Set.MapsTo (front P n) (cube P (n+2)).sub (prod S (cube P n)).sub := by
  rintro ⟨v,x⟩ (⟨i,hi⟩|hx)
  · cases i using Fin.cases with
    | zero => exact .inl ((sphereTwo_boundary ![v 0,v 1]).mpr ⟨0,hi⟩)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact .inl ((sphereTwo_boundary ![v 0,v 1]).mpr ⟨1,hi⟩)
      | succ i => exact .inr (.inl ⟨i,hi⟩)
  exact .inr (.inr hx)

def back (P : Pair.{0}) n :
    C((cube P (n+2)).space,(wedge (suspended n (space P)).point).space) :=
  ⟨fun z => (ins P n (front P n z).2,(front P n z).1),by fun_prop⟩

lemma back_sub (P : Pair.{0}) n :
    Set.MapsTo (back P n) (cube P (n+2)).sub (wedge (suspended n (space P)).point).sub :=
  fun _ h => Or.symm (Or.imp id (fun e => ins_sub P n e) (front_sub P n h))

lemma raise_res (P : Pair.{0}) n (x : D P n) :
    coordK P (n+2) (raise _ (nicePair P) n x) =
      res _ _ (back P n) (back_sub P n) (toSmash (suspended n (space P)) x) := by
  let Y := suspended n (space P)
  let W := wedge Y.point
  let a := (dbl Y).comp ((move (twice n (space P))).comp (coordMap P (n+2)))
  have eq (z : (cube P (n+2)).space) : collapse W.sub W.closed (back P n z) =
      a.hom (collapse (cube P (n+2)).sub (cube P (n+2)).closed z) := by
    rcases z with ⟨v,y⟩
    change _ = dbl Y (move (twice n (space P)) (coordMap P (n+2) _))
    rw [coordMap_eq,twice_insert]
    exact (dbl_eq Y (v 0) (v 1) _).symm
  apply Subtype.ext
  rw [coord_val,res_val _ _ _ _ a.hom eq a.point_eq.symm]
  let k := niceN (nicePair P) (n+2)
  let l := niceN (niceN (nicePair P) n) 2
  change (rp (nicePair _) k (coordMap P (n+2))
    (transfer (twice n (space P)) (up0 Y x))).val =
    (rp (nicePair _) (nicePair W) a (toSmash Y x)).val
  rw [transfer_eq k l]
  change (rp _ _ _ (rp _ _ _ (rp l (nicePair W) (dbl Y) (toSmash Y x)))).val = _
  rw [← rp_comp,← rp_comp]

/-- In cube coordinates the transition puts the oriented Bott square before the old coordinates. -/
lemma raise_coord (P : Pair.{0}) n (x : D P n) :
    coordK P (n+2) (raise _ (nicePair P) n x) =
      res _ _ (front P n) (front_sub P n) (boxK S _ hopf (coordK P n x)) := by
  rw [raise_res,smash_box,boxK_swap,coord_res]
  have E := boxK_nat S (cube P n) S (pt (suspended n (space P))) (ContinuousMap.id _)
    (fun _ h => h) (ins P n) (ins_sub P n) hopf (single (suspended n (space P)) x)
  rw [res_id] at E
  erw [E,res_comp,res_comp]
  rfl

local notation "pr" => Products.pull compareK pullback
local notation "ex" => Products.ext compareK pullback multiply

lemma raise_pr (P Q : Pair.{0}) n f h x :
    pr P Q (n+2) f h (raise _ (nicePair Q) n x) =
    raise _ (nicePair P) n (pr P Q n f h x) := by
  apply (coordK P _).injective
  rw [pr_eq,raise_coord,raise_coord,pr_eq]
  have E := boxK_nat S (cube P n) S (cube Q n) (ContinuousMap.id _) (fun _ i => i)
    ((ContinuousMap.id (Cube n)).prodMap f) (fun _ i => Or.imp id (fun j => h j) i) hopf (coordK Q n x)
  rw [res_id] at E
  rw [E,res_comp,res_comp]
  rfl

lemma chart_pr : ChartPull raise nicePair compareK pullback := by
  intro P Q q i v f h x
  exact (chart_natural raise (nicePair P) (nicePair Q) q
    (fun n => AddMonoidHom.mk' (pr P Q n f h) (pull_add P Q n f h))
    (fun n z => raise_pr P Q n f h z) i v x).symm

/-- Reassociating the three coordinate blocks commutes with the product. The first block has even dimension. -/
lemma raise_ex (P Q : Pair.{0}) i j x y :
    degCast (prod P Q) (show i+2+j = i+j+2 by omega)
      (ex P Q (i+2) j (raise _ (nicePair P) i x) y) =
    raise _ (nicePair (prod P Q)) (i+j) (ex P Q i j x y) := by
  have sign2 : sign (i+2) j = sign i j := by
    unfold sign
    rw [Nat.add_mul,pow_add,pow_mul]; norm_num
  apply (coordK _ _).injective
  rw [Products.cast_eq,ex_eq,raise_coord,raise_coord,ex_eq,sign2]
  have E := boxK_l (cube P (i+2)) (cube Q j) (prod S (cube P i)) 1
    (front P i) (front_sub P i) (boxK _ _ hopf (coordK P i x)) (coordK Q j y)
  simp only [one_smul] at E
  rw [E,boxK_r,boxK_assoc]
  simp only [map_zsmul,res_comp]
  congr 1
  apply res_eq
  rintro ⟨v,a,d⟩
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
  · rfl
  · funext k; rfl
  · funext k
    apply congrArg v
    apply Fin.ext
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma compatible : Compatible raise nicePair compareK pullback multiply := by
  intro P Q q u i j v w x y
  have a : i+2+j = i+j+2 := by omega
  exact (chart_cast raise _ (nicePair (prod P Q)) _ _ _ a (plusValid (plusTwo v) w)
    (plusTwo (plusValid v w)) (ex P Q (i+2) j (raise _ (nicePair P) i x) y)).symm.trans
    ((congrArg (charts raise _ (nicePair (prod P Q)) _ _ (plusTwo (plusValid v w)))
      (raise_ex P Q i j x y)).trans (transition _ _ _ _ _ _ _ _))

lemma graded : Graded compareK.{0} pullback multiply times := by
  refine ⟨Products.comparison,?_,ext_left,ext_right,ext_nat,ext_assoc,ext_swap,cup_assoc,cup_comm,?_⟩
  · intro P n i
    refine ⟨reflect_sub P n i,fun x => ?_⟩
    apply (idx (cube P n)).injective
    rw [← res_idx,reflect_neg]
    exact (map_neg (coordK P n) x).symm
  · intro X _ _ _
    let P := absolute X
    let a := AddEquiv.ofBijective (forgetR P) (emptyEquiv P rfl)
    refine ⟨a,pb (collapse P.sub P.closed),pb_of _,fun _ => rfl,cup_zero P,?_⟩
    intro n x
    exact cup_unit P rfl _ (a.apply_symm_apply (line X)) n x

theorem multiplication : ExteriorLaw (charts raise) nicePair compareK pullback multiply :=
  multiply_all raise nicePair compareK pullback multiply graded chart_pr compatible

abbrev sigmaKU := shifts raise niceSusp
abbrev chart := charts raise

/-- Use indices n+1 on the subspace and ambient space, and n on the target of the connecting map. -/
lemma exact_pair (i : BasedMap X Y) (j : BasedMap Y Z) (d : BasedMap Z (suspension X))
    (a : Nice X) (h : Nice Y) (k : Nice Z)
    (st : ∀ n, AllStages i j n ∧ AllStages j d n ∧ AllStages d (suspMap i) n)
    (q : ℤ) :
    let δ := (maps (q+1) k (niceSusp _ a) d).comp (sigmaKU q X a).toAddMonoidHom
    Exact (maps q h k j) (maps q a h i) ∧ Exact (maps q a h i) δ ∧
      Exact δ (maps (q+1) h k j) := by
  let n := (q+1).natAbs
  have v := valid (q+1)
  let w := shiftValid v
  let δ := (maps (q+1) k (niceSusp _ a) d).comp (sigmaKU q X a).toAddMonoidHom
  have hd (z : G (n+1) X) :
      δ (chart X a q (n+1) w z) =
        chart Z k (q+1) n v (atN k (niceSusp _ a) d n z) := by
    change maps (q+1) k (niceSusp X a) d (shifts raise niceSusp q X a (charts raise X a q (n+1) w z)) = _
    rw [shifts_apply raise niceSusp iter q X a (niceSusp _ a) n w v]
    exact maps_chart _ commutes _ _ _ _ _ _ _
  refine ⟨exactN a h k i j _ (st _).1,?_,?_⟩
  · exact transportExact (chart Y h q _ w) (chart X a q _ w) (chart Z k _ _ v)
      (maps_chart _ commutes _ _ _ i _ w) hd
      (exactN k (niceSusp _ a) (niceSusp _ h) d (suspMap i) n (st n).2.2)
  · exact transportExact (chart X a q _ w) (chart Z k _ _ v) (chart Y h _ _ v)
      hd (maps_chart _ commutes _ _ _ j _ v)
      (exactN h k (niceSusp _ a) j d n (st n).2.1)

lemma pairs : Pairs maps sigmaKU := by
  intro T _ _ _ _ A h
  let := isCompact_iff_compactSpace.mp h.isCompact
  let i := incl A.carrier
  let j := extend (collapse A.carrier h)
  obtain ⟨a,r,eq,cyl,e,f⟩ := compareCone A h
  obtain ⟨u,v,w⟩ := RelativeSequence.transfer i a r e f
  rw [eq] at u v
  have x := plusGood A.carrier
  have y := plusGood T
  have z := pairGood A h
  have hx : Nice (pointed A.carrier) := ⟨x.compact,x.sep⟩
  have hy : Nice (pointed T) := ⟨y.compact,y.sep⟩
  have hz : Nice (pairSpace A.carrier h) := ⟨z.compact,z.sep⟩
  exact ⟨r,a,Cofiber.boundary i,eq,cyl,e,f,⟨fun _ => rfl,fun _ _ => rfl⟩,
    hx,hy,hz,niceSusp _ hx,exact_pair i j _ hx hy hz (fun n =>
      ⟨allK x y z u n,allK y z (susGood x) v n,allK z (susGood x) (susGood y) w n⟩)⟩

lemma niceZero : Nice S0 := ⟨(plusGood Unit).compact,(plusGood Unit).sep⟩

lemma pointRank : Function.Bijective (rankAt ℂ ()) := by
    constructor
    · intro x y h
      exact (ConnectiveK.point_class x).trans ((congrArg (· • line Unit) h).trans
        (ConnectiveK.point_class y).symm)
    · intro z
      exact ⟨z • line Unit,by rw [map_zsmul,ConnectiveK.pt_rank,smul_eq_mul,mul_one]⟩

lemma rankIso : ∃ e : ℤ ≃+ G 0 S0, ∀ z, rankAt ℂ (Sum.inl () : S0) (e z).val = z := by
  have bij := pointRank
  obtain ⟨a,p,hp,ha⟩ := plusIso Unit
  let e := a.trans (AddEquiv.ofBijective _ bij)
  have value (z : G 0 S0) : e z = rankAt ℂ (Sum.inl () : S0) z.val := by
    let := niceZero.1; let := niceZero.2
    change rankAt ℂ () (a z) = _
    rw [ha]
    have r : ∀ x : BundleKSpec.K0 S0, rankAt ℂ () (p x) = rankAt ℂ (Sum.inl () : S0) x := by
      intro x
      induction x using byBundles with
      | s x y i j => rw [map_sub,map_sub,i,j,map_sub]
      | h E => rw [hp]; rfl
    exact r _
  exact ⟨e.symm,fun z => (value (e.symm z)).symm.trans (e.apply_symm_apply z)⟩

def circleQ : C(Cube 1,suspension S0) :=
  ⟨fun v => suspMk S0 (v 0) (Sum.inl ()),(continuous_suspMk S0).comp (f := fun v : Cube 1 => (v 0,(Sum.inl () : S0)))
    ((continuous_apply 0).prodMk continuous_const)⟩

lemma circle_sep (v : Cube 1) (h : ¬ face v) (t : I) (x : S0)
    (e : circleQ v = suspMk S0 t x) : (v 0,(Sum.inl () : S0)) = (t,x) := by
  let p := (v 0,(Sum.inl () : S0))
  let g : suspension S0 → Prop := Quot.lift (fun a => p = a) (by
    intro a b r
    have hn : ¬ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = S0.point) := by
      rintro (l|l|l)
      · exact h ⟨0,.inl l⟩
      · exact h ⟨0,.inr l⟩
      cases l
    exact propext ⟨fun eq => (hn (eq.symm ▸ r.1)).elim,fun eq => (hn (eq.symm ▸ r.2)).elim⟩)
  exact (congrArg g e).mp rfl

lemma oddBase : Subsingleton (G 1 S0) := by
  have h := niceSusp S0 niceZero
  let := h.1; let := h.2
  have sur : Function.Surjective circleQ := by
    rintro ⟨t,(x|x)⟩ <;> cases x
    · exact ⟨fun _ => t,rfl⟩
    · exact ⟨0,(Cofiber.susZero S0 _).trans (Cofiber.susPt S0 t).symm⟩
  have bd (v) : circleQ v = (suspension S0).point ↔ v ∈ P202Specs.Topology.CubeBoundary 1 := by
    constructor
    · intro e
      by_contra hn
      have a := congrArg Prod.snd (circle_sep v hn 0 S0.point e)
      cases a
    · rintro ⟨i,hi⟩
      rw [Subsingleton.elim i 0] at hi
      exact suspMk_eq_point (hi.imp_right Or.inl)
  have fib (v w) (e : circleQ v = circleQ w) : v = w ∨ circleQ v = (suspension S0).point := by
    by_cases a : face v
    · exact .inr ((bd v).mpr a)
    left; funext i
    rw [Subsingleton.elim i 0]
    exact congrArg Prod.fst (circle_sep v a (w 0) (Sum.inl ()) e)
  exact ConnectiveK.red_one (X := suspension S0) (x := (suspension S0).point) (q := circleQ) (ConnectiveK.vertex_of_cube _ _ sur bd fib)
    (.of_surjective_continuous sur circleQ.continuous) bd fib

def evenIso : ∀ j : ℕ, ℤ ≃+ G (2*j) S0
  | 0 => rankIso.choose
  | j+1 => (evenIso j).trans (raise S0 niceZero (2*j))

lemma spheres : Spheres raise := by
  refine ⟨niceZero,evenIso,rankIso.choose_spec,fun j z => rfl,?_⟩
  intro j
  induction j with
  | zero => exact oddBase
  | succ j ih => exact (raise S0 niceZero (2*j+1)).symm.injective.subsingleton

open CentralSpec.Periodic
open ConnectedLiftSpec (post)
open CofiberSpec (cls)

lemma post_pull (f : BasedMap X Y) {W : B} (g : BasedMap Z W) (a : Spaces.Classes Y Z) :
    post g X (CofiberSpec.pull f Z a) = CofiberSpec.pull f W (post g Y a) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep a
  rfl

lemma fin (h : FiniteBased X) : StableGrass.FinCW X := by
  obtain ⟨c,hc,_⟩ := PeriodicK.vertex h
  exact ⟨c,hc⟩

/-- The comparison through the two weak equivalences commutes with precomposition. -/
lemma natural {K : Connective} {U : Inversion K} (W : Bridge U) : Natural W := by
  choose e he using fun (X : B) (h : FiniteBased X) => PeriodicK.identify W h
  refine ⟨e,he,?_⟩
  intro X Y h k f r hr z
  let := h.1; let := (niceF h).2; let := k.1; let := (niceF k).2
  obtain ⟨_,_,_,_,_,_,_,_,_,c⟩ := K.comparison
  obtain ⟨_,_,_,_,_,_,nat,base⟩ := (c Y (fin k)).2.2
  obtain ⟨g,hg,pg⟩ := (base Y.point (PeriodicK.vertex k)).1 z
  let a : BasedMap Y ConnectiveSpec.D := ⟨g,pg⟩
  obtain ⟨p,hp,ep⟩ := hr
  have ha : K.B X (r z).val (a.comp f).hom := by
    rw [ep]
    exact nat X (fin h) f.hom p hp _ _ hg
  obtain ⟨b,hb⟩ := (PeriodicK.weakPost k.2.some _ W.back).2
    (post (onZero (W.η.app (ConnectiveSpec.spectrum K.a K.v))) Y (cls a))
  erw [(he Y k).1 z a hg b hb,(he X h).1 _ (a.comp f) ha (CofiberSpec.pull f _ b)
    (by rw [post_pull,hb,← post_pull]; rfl)]
  exact post_pull _ _ _

lemma tensor_unique {t : Binary.{0}} (ht : TensorRing t) : t = times := by
  funext X _ _ _
  apply AddMonoidHom.ext; intro x
  apply AddMonoidHom.ext; intro y
  induction x using byBundles with
  | s x z i j => simp only [map_sub,AddMonoidHom.sub_apply,i,j]
  | h E =>
    induction y using byBundles with
    | s y z i j => simp only [map_sub,i,j]
    | h F => rw [ht.tensor,tensorRing.tensor]

lemma realized : Realized times := by
  obtain ⟨p,K,U,cl,P,y,f,a,F,w,W,t,can,bot,sgn,laur,comp,ht,ext,_,deg,reg,gr,pair⟩ :=
    PeriodicK.localization
  have e := tensor_unique ht
  subst t
  exact ⟨p,K,U,cl,P,y,f,a,F,w,W,can,bot,sgn,laur,comp,ext,natural W,deg,reg,gr,pair⟩

def adjClass (X Y : B) : Spaces.Classes (suspension X) Y ≃ Spaces.Classes X (Cofiber.loops Y) :=
  let a : Spaces.Classes (suspension X) Y → Spaces.Classes X (Cofiber.loops Y) :=
    Quotient.lift (fun g => cls (Cofiber.adj g)) (fun g k h => (Cofiber.adjEq g k).mp (Quotient.sound h))
  Equiv.ofBijective a (by
    constructor
    · intro x y h
      obtain ⟨x,rfl⟩ := Quotient.exists_rep x
      obtain ⟨y,rfl⟩ := Quotient.exists_rep y
      exact (Cofiber.adjEq x y).mpr h
    · intro y
      obtain ⟨y,rfl⟩ := Quotient.exists_rep y
      exact ⟨cls (Cofiber.unadj y),rfl⟩)

lemma wedgeN {J : Type} (A : J → B) (n : ℕ) (Y : B) :
    Function.Bijective (fun z => fun i => CofiberSpec.pull (sm (wedgeInclusion A i) n) Y z) := by
  induction n using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    cases n with
    | zero => exact classWedge A Y
    | succ n =>
      let a (X : B) (m : ℕ) (T : B) : Spaces.Classes (suspended (m+1) X) T ≃
          Spaces.Classes (suspended m X) (Cofiber.loops T) :=
        (Equiv.cast (congrArg (fun V => Spaces.Classes V T) (outer m X))).trans (adjClass _ _)
      apply bijCompare (a _ n Y) (Equiv.piCongrRight (fun i => a (A i) n Y)) _ _
        _ (ih n (by omega) (Cofiber.loops Y))
      intro z
      funext i
      change a (A i) n Y (CofiberSpec.pull (sm (wedgeInclusion A i) (n+1)) Y z) = _
      have nat (X Z : B) (f : BasedMap X Z) (m : ℕ) (z : Spaces.Classes (suspended (m+1) Z) Y) :
          a X m Y (CofiberSpec.pull (sm f (m+1)) Y z) =
          CofiberSpec.pull (sm f m) _ (a Z m Y z) := by
        induction m generalizing X Z with
        | zero => obtain ⟨z,rfl⟩ := Quotient.exists_rep z; rfl
        | succ m hm => exact hm (suspension X) (suspension Z) (suspMap f) z
      exact nat _ _ _ _ _

lemma wedge_all (q : ℤ) {J : Type} (A : J → B) (h : ∀ i, FiniteBased (A i))
    (k : FiniteBased (wedgeSpace A)) (u : Nice (wedgeSpace A)) (v : ∀ i, Nice (A i)) :
    Function.Bijective (fun z => fun i => maps q (v i) u (wedgeInclusion A i) z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,W,_,_,_,_,_,_,hn,_⟩ := realized
  obtain ⟨e,_,he⟩ := hn
  apply bijCompare (e _ (PeriodicK.suspendedFinite k q.natAbs))
    (Equiv.piCongrRight (fun i => e _ (PeriodicK.suspendedFinite (h i) q.natAbs))) _ _
    _ (wedgeN A q.natAbs (target W))
  intro z
  funext i
  exact he _ _ _ _ (rp_ind (niceN (v i) q.natAbs) (niceN u q.natAbs)
    (sm (wedgeInclusion A i) q.natAbs)) z

lemma extension : Extension times raise chart maps sigmaKU := by
  refine ⟨niceSusp,?_,iter,norm raise,transition raise,?_,shifts_apply raise niceSusp iter,
    maps_id,(fun q {_ _ _} => maps_comp q),(fun q {_ _} => maps_hom q),(fun q {_ _} => maps_excision q),fun q _ _ => wedge_all q⟩
  · intro X _ _
    exact up0_bott X
  · intro q X Y h k f n v
    exact ⟨atN h k f n,rp_ind _ _ _,maps_chart raise commutes q h k f n v⟩


lemma minusValid {q n} (v : Valid q n) : Valid (q-2) n := by unfold Valid at *; omega

def perAt q X (h : Nice X) n (v : Valid q n) : H q X ≃+ H (q-2) X :=
  (chart X h q n v).symm.trans (chart X h _ _ (minusValid v))

lemma periodicity : Periodic chart maps sigmaKU := by
  let a := fun q X h => perAt q X h _ (lowValid q)
  have act (q X h n v w z) : a q X h (chart X h q n v z) = chart X h (q-2) n w z := by
    have eq := constant q (perAt q X h) (by
      intro i u
      apply AddEquiv.ext; intro x
      obtain ⟨y,rfl⟩ := (chart X h q i u).surjective x
      conv_lhs => arg 2; rw [← transition raise X h q i u (plusTwo u) y]
      simp only [perAt,chart,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
      exact transition _ _ _ _ _ _ _ _) n v
    unfold a
    rw [← eq]
    exact congrArg (chart X h _ n w) (AddEquiv.symm_apply_apply _ _)
  refine ⟨a,act,?_,?_⟩
  · intro q X Y h k f z
    obtain ⟨y,rfl⟩ := (chart Y k q _ (valid q)).surjective z
    erw [maps_chart raise commutes q h k f _ (valid q),act _ _ _ _ _ (minusValid (valid q)),
      act _ _ _ _ _ (minusValid (valid q)),maps_chart raise commutes _ h k f _ (minusValid (valid q))]
  · intro q X Y h k l m f z
    let v := valid (q+1)
    let w := shiftValid v
    obtain ⟨y,rfl⟩ := (chart Y k q _ w).surjective z
    erw [maps_chart raise commutes q h k f _ w,shifts_apply raise niceSusp iter q X h l _ w v,
      shifts_apply raise niceSusp iter q Y k m _ w v,maps_chart raise commutes _ l m _ _ v]
    rfl

lemma sm_insert (f : BasedMap X Y) n (v : Cube n) x :
    sm f n (insert X n v x) = insert Y n v (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have nat (m : ℕ) {A D : B} (g : BasedMap A D) y :
        move (outer m D) (sm g (m+1) y) = suspMap (sm g m) (move (outer m A) y) := by
      induction m generalizing A D with
      | zero => rfl
      | succ m hm => exact hm (suspMap g) y
    have inj {A D : B} (e : A = D) : Function.Injective (move e) := by subst D; exact Function.injective_id
    apply inj (outer n Y)
    rw [nat,map_insert,map_insert,suspMap_mk,ih]

lemma quotient_pull (P Q : Pair.{0}) (f : C(P.space,Q.space)) l (g : BasedMap (space P) (space Q))
    (eq : ∀ x, g (collapse P.sub P.closed x) = collapse Q.sub Q.closed (f x)) n (x : D Q n) :
    atN (nicePair P) (nicePair Q) g n x = pr P Q n f l x := by
  apply (coordK P n).injective
  rw [pr_eq]
  let G := (coordMap Q n)
  let F := sm g n
  let E : space (cube Q n) ≃ₜ suspended n (space Q) := (comparison Q n).2.choose
  let b : C(suspended n (space Q),space (cube Q n)) := ⟨E.symm,E.symm.continuous⟩
  let k := b.comp (F.hom.comp (coordMap P n).hom)
  have ek (z) : G (k z) = F (coordMap P n z) := E.apply_symm_apply _
  have inj : Function.Injective G := E.injective
  have diagram (z : (cube P n).space) :
      collapse (cube Q n).sub (cube Q n).closed (z.1,f z.2) =
      k (collapse (cube P n).sub (cube P n).closed z) := by
    apply inj
    rw [ek]
    unfold F G
    rcases z with ⟨v,x⟩
    rw [coordMap_eq,coordMap_eq,sm_insert,eq]
  have pt : (space (cube Q n)).point = k (space (cube P n)).point := by
    apply inj
    rw [ek,G.point_eq,(coordMap P n).point_eq,F.point_eq]
  apply Subtype.ext
  rw [res_val _ _ _ _ k diagram pt,coord_val,coord_val]
  change pb (coordMap P n).hom (pb F.hom x.val) = pb k (pb G.hom x.val)
  rw [pb_comp,pb_comp,show G.hom.comp k = F.hom.comp (coordMap P n).hom from ContinuousMap.ext ek]

lemma outside (P : Pair.{0}) {x : P.space} (hx : x ∈ P.subᶜ) :
    collapse P.sub P.closed x ≠ (space P).point := by
  classical
  let : TopologicalSpace (Option P.space) := ⊤
  let d : C(P.space,Option P.space) := ⟨fun y => if y ∈ P.sub then none else some y,continuous_top⟩
  obtain ⟨g,h,e⟩ := (spaceModel P).lift d none (fun y hy => ite_eq_left hy)
  intro a
  have b := (h x).symm.trans ((congrArg g a).trans e)
  change (if x ∈ P.sub then none else some x) = none at b
  rw [ite_eq_right (show x ∉ P.sub from hx)] at b
  cases b

lemma cover (P : Pair.{0}) (z : space P) : z = (space P).point ∨
    ∃ x ∈ P.subᶜ, collapse P.sub P.closed x = z := by
  rcases (spaceModel P).onto z with h|⟨x,rfl⟩
  · exact .inl h
  by_cases hx : x ∈ P.sub
  · exact .inl ((spaceModel P).base x hx)
  exact .inr ⟨x,hx,rfl⟩

lemma pairMaps : PairMaps maps nicePair compareK pullback := by
  intro P Q f l
  obtain ⟨a,h,e⟩ := (spaceModel P).lift ((collapse Q.sub Q.closed).comp f) (space Q).point
    (fun x hx => (spaceModel Q).base _ (l hx))
  let g : BasedMap (space P) (space Q) := ⟨a,e⟩
  have eq (x) : g (collapse P.sub P.closed x) = collapse Q.sub Q.closed (f x) := h x
  refine ⟨g,eq,fun q x => quotient_pull P Q f l g eq q.natAbs x,?_⟩
  intro bij
  suffices iso : IsHomeomorph g.hom from ⟨iso,fun q => maps_excision q _ _ g iso⟩
  refine isHomeomorph_iff_continuous_bijective.mpr ⟨g.hom.continuous,?_,?_⟩
  · intro x y t
    rcases cover P x with rfl|⟨x,hx,rfl⟩ <;> rcases cover P y with rfl|⟨y,hy,rfl⟩
    · rfl
    · exact (outside Q (bij.1 hy) ((eq y).symm.trans (t.symm.trans e))).elim
    · exact (outside Q (bij.1 hx) ((eq x).symm.trans (t.trans e))).elim
    · exact congrArg (collapse P.sub P.closed) (bij.2.1 hx hy
        (ConnectiveK.collapse_faithful Q _ _ ((eq x).symm.trans (t.trans (eq y))) (bij.1 hx)))
  · intro y
    rcases cover Q y with rfl|⟨y,hy,rfl⟩
    · exact ⟨_,e⟩
    obtain ⟨x,_,rfl⟩ := bij.2.2 hy
    exact ⟨_,eq x⟩

abbrev internal : Internal := fun P q u x y =>
  pr P (prod P P) (q+u).natAbs (diag P.space) (fun _ h => Or.inl h)
    (multAt raise nicePair compareK pullback multiply P P q u _ (lowValid q) _ (lowValid u) x y)

lemma internal_stage P q u i j (v : Valid q i) (w : Valid u j) (l : Valid (q+u) (i+j)) x y :
    internal P q u (chart _ (nicePair P) q i v x) (chart _ (nicePair P) u j w y) =
      chart _ (nicePair P) _ _ l (cup compareK pullback multiply P i j x y) := by
  unfold internal chart
  rw [mult_stage _ _ _ _ _ graded chart_pr compatible P P q u i j v w l]
  exact (chart_pr _ _ _ _ l _ _ _).symm

abbrev pointPair := absolute Unit
lemma evenValid (q : ℤ) (h : Even q) : Valid q 0 := by
  obtain ⟨k,rfl⟩ := h; unfold Valid; omega

lemma point_iso : ∃ a : ℤ ≃+ D pointPair 0, ∀ z, forgetR pointPair (a z) = z • line Unit := by
  let e := (AddEquiv.ofBijective (forgetR pointPair) (emptyEquiv pointPair rfl)).trans
    (AddEquiv.ofBijective _ pointRank)
  exact ⟨e.symm,fun z => (ConnectiveK.point_class _).trans
    (congrArg (· • line Unit) (e.apply_symm_apply z))⟩

/-- The chart with suspension index zero identifies each even degree with the rank group. -/
lemma coefficients : Coefficients chart nicePair internal := by
  obtain ⟨a,ha⟩ := point_iso
  let b (q : ℤ) (h : Even q) := a.trans (chart _ (nicePair pointPair) q 0 (evenValid q h))
  have zero (z) : b 0 Even.zero z = a z := by
    change charts raise _ (nicePair pointPair) 0 (0 : ℤ).natAbs (valid 0) (a z) = _
    rw [norm]; rfl
  refine ⟨?_,b,?_,?_,?_⟩
  · intro q h
    have v : Valid q 1 := by
      rw [Int.even_iff] at h
      unfold Valid; omega
    have e : space pointPair = S0 := by
      change pairSpace (∅ : Set Unit) isClosed_empty = _
      simp [pairSpace,S0,RelativeSequence.pointed]
    have t : Subsingleton (G 1 (space pointPair)) := by rw [e]; exact oddBase
    exact (chart _ (nicePair pointPair) q 1 v).symm.injective.subsingleton
  · intro q u hq hu z w
    have eq : cup compareK pullback multiply pointPair 0 0 (a z) (a w) = a (z*w) := by
      apply (emptyEquiv pointPair rfl).1
      rw [cup_zero,ha,ha,ha]
      change times Unit (z • line Unit) (w • line Unit) = _
      rw [map_zsmul,tensorRing.comm,tensorRing.unit,← mul_smul,mul_comm]
    exact (internal_stage pointPair q u 0 0 (evenValid q hq) (evenValid u hu)
      (evenValid _ (hq.add hu)) (a z) (a w)).trans
      (congrArg (chart _ (nicePair pointPair) _ _ (evenValid _ (hq.add hu))) eq)
  · intro q h z
    rw [zero]; rfl
  · rw [zero]
    let f := collapse pointPair.sub pointPair.closed
    have r (x : BundleKSpec.K0 (space pointPair)) :
        rankAt ℂ () (pb f x) = rankAt ℂ (f ()) x := by
      induction x using byBundles with
      | s x y i j => rw [map_sub,map_sub,i,j,map_sub]
      | h E => rw [pb_of]; rfl
    have h : rankAt ℂ () (forgetR pointPair (a 1)) = 1 := by
      rw [ha,one_smul]; exact ConnectiveK.pt_rank
    exact (r (a 1).val).symm.trans h

/-- TOP-05, Theorem 3.6. Periodic complex K-theory on finite CW pairs. -/
theorem periodic : result :=
  ⟨times,raise,chart,maps,sigmaKU,tensorRing,extension,pairs,spheres,realized,
    ⟨nicePair,compareK,pullback,multiply,internal,concreteLaws,graded,multiplication,
      pairMaps,coefficients,internal_stage⟩,periodicity⟩


namespace GradedComparison
open OrthogonalSpec (Seq)
open TriangleSpec
open JointGeometry.StableModels
open JointGeometry.CWReplacement.Specs (adjoint)
open private forwardShift_convenientShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
set_option maxHeartbeats 2400000

open JointGeometry.StableModels.Specs (suspensionSpectrumExtension)
open JointGeometry.StableModels.SuspensionGeometry.Specs (suspensionShiftLevel)
open private comparisonFunctor firstProjection endpointProjection
  firstProjection_stableEquivalence projectionHomotopy graphConstant from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionRectification
open private stable_right_leg from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionStableComparison
open private continuous_into_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement_LoopTelescope

abbrev pass {X : B} (h : IsCGWH X) : Free (suspension X) (sc h) ⟶ T.obj (Free X h) :=
  ⟨suspensionSpectrumExtension (.id _)⟩

/-- Rectify using the path graph, retaining its constant-path lift on
suspension spectra. This fixes the sign on the free generator. -/
lemma oriented :
    ∃ e : CentralSpec.Periodic.S ⋙ L ≅ T ⋙ L, ∀ (X : B) (h : IsCGWH X),
      L.map (PeriodicK.SI Triangles.freeCofiber X h).hom ≫ (e.app (Free X h)).hom =
        L.map (pass h) := by
  obtain ⟨H⟩ := SuspensionGeometry.suspensionShiftCoherence.{0}
  let hn : SuspensionGeometry.Specs.Expected.suspensionShiftLevel_naturality.{0} := SuspensionGeometry.suspensionShiftLevel_naturality.{0}
  let A := comparisonFunctor H hn
  let p := firstProjection H hn
  let q := endpointProjection H hn
  let u := Functor.whiskerRight p L
  let v := Functor.whiskerRight q L
  have hp := firstProjection_stableEquivalence H hn
  have (E : Seq.{0}) : IsIso (u.app E) := convenientStableEquivalence.Q_inverts _ (hp E)
  have (E : Seq.{0}) : IsIso (v.app E) := convenientStableEquivalence.Q_inverts _
    (stable_right_leg p q hp (fun Z n => ⟨(projectionHomotopy H hn Z n).symm⟩) E)
  have : IsIso u := NatIso.isIso_of_isIso_app u
  have : IsIso v := NatIso.isIso_of_isIso_app v
  refine ⟨(asIso u).symm ≪≫ asIso v,?_⟩
  intro X h
  let E := Free X h
  let c := graphConstant (suspensionShiftLevel E 0)
  have hc := @continuous_into_kification _ _ _ _ (sc h).1 _ c.hom.continuous
  let l : BasedMap (suspension X) ((A.obj E).obj.stage 0) :=
    ⟨⟨fun x => c x,hc⟩,c.point_eq⟩
  let r : Free (suspension X) (sc h) ⟶ A.obj E := ⟨suspensionSpectrumExtension l⟩
  have left : r ≫ p.app E = (PeriodicK.SI Triangles.freeCofiber X h).hom := by
    apply ObjectProperty.hom_ext convenientStages
    apply (suspensionSpectrumStrictAdjunction _ _).injective
    apply BasedMap.ext
    intro x
    exact ((Triangles.freeCofiber (X := ⟨X,h⟩) (Y := ⟨X,h⟩)
      (.id _)).choose_spec.choose_spec.2.choose_spec.choose_spec.1 x).symm
  have right : r ≫ q.app E = pass h := by
    apply ObjectProperty.hom_ext convenientStages
    apply (suspensionSpectrumStrictAdjunction _ _).injective
    apply BasedMap.ext
    intro x
    exact Quot.inductionOn x fun _ => rfl
  rw [← left,← right,L.map_comp,L.map_comp,Category.assoc]
  change L.map r ≫ ((asIso u).app E).hom ≫ ((asIso u).app E).inv ≫ ((asIso v).app E).hom = _
  rw [Iso.hom_inv_id_assoc]
  rfl

def coords : Coordinates where
  E := stableShiftEquivalence
  src := oriented.choose ≪≫ stableShiftEquivalence_forward.some
  tgt := stableShiftEquivalence_forward.some
  next := forwardShift_convenientShift
  free := PeriodicK.SI Triangles.freeCofiber
  orientation X h := (Triangles.freeCofiber (X := ⟨X,h⟩) (Y := ⟨X,h⟩)
    (.id _)).choose_spec.choose_spec.2.choose_spec.choose_spec.1

section Descent
local instance : L.{0}.IsLocalization convenientStableEquivalence :=
  inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)
variable {A B' D : Seq.{0}} {F G : Seq.{0} ⥤ Seq.{0}} {J K : C ⥤ C}
def via (a : F ⋙ L ≅ L ⋙ J) (f : L.obj A ⟶ L.obj B') :=
  (a.app A).hom ≫ J.map f ≫ (a.app B').inv

lemma via_unique (a : F ⋙ L ≅ L ⋙ J) (b : F ⋙ L ≅ L ⋙ K)
    (f : L.obj A ⟶ L.obj B') : via a f = via b f := by
  let H := Localization.fullyFaithfulWhiskeringLeft L convenientStableEquivalence C
  let u : J ⟶ K := H.preimage (a.inv ≫ b.hom)
  have e (X : Seq.{0}) : u.app (L.obj X) = (a.app X).inv ≫ (b.app X).hom :=
    NatTrans.congr_app (H.map_preimage (a.inv ≫ b.hom)) X
  have n := u.naturality f
  rw [e,e] at n
  unfold via
  apply (cancel_mono (b.app B').hom).mp
  rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,n,Category.assoc,Iso.hom_inv_id_assoc]

def block (a : F ⋙ L ≅ L ⋙ J) (b : G ⋙ L ≅ L ⋙ K) :
    (F ⋙ G) ⋙ L ≅ L ⋙ J ⋙ K :=
  Functor.isoWhiskerLeft F b ≪≫ Functor.isoWhiskerRight a K

lemma via_block (a : F ⋙ L ≅ L ⋙ J) (b : G ⋙ L ≅ L ⋙ K)
    (f : L.obj A ⟶ L.obj B') : via (block a b) f = via b (via a f) := by
  simp [via,block,Category.assoc]

abbrev sMap {A B' : Seq.{0}} (f : L.obj A ⟶ L.obj B') := via coords.src f
abbrev tMap {A B' : Seq.{0}} (f : L.obj A ⟶ L.obj B') := via coords.tgt f
lemma ts (f : L.obj A ⟶ L.obj B') : tMap (sMap f) = sMap (tMap f) := by
  let i : (CentralSpec.Periodic.S ⋙ T) ≅ (T ⋙ CentralSpec.Periodic.S) :=
    NatIso.ofComponents (fun X => Iso.refl _) (by intros; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let k := Functor.isoWhiskerRight i L ≪≫ block coords.tgt coords.src
  refine (via_block coords.src coords.tgt f).symm.trans
    ((via_unique (block coords.src coords.tgt) k f).trans ?_)
  have eq : via k f = via (block coords.tgt coords.src) f := by
    simp [via,k,i]
    erw [L.map_id,Category.comp_id]
  exact eq.trans (via_block coords.tgt coords.src f)

lemma via_map (a : F ⋙ L ≅ L ⋙ J) (f : A ⟶ B') : via a (L.map f) = L.map (F.map f) := by
  have n : (a.app A).hom ≫ J.map (L.map f) = L.map (F.map f) ≫ (a.app B').hom :=
    (a.hom.naturality f).symm
  unfold via
  rw [← Category.assoc,n,Category.assoc,Iso.hom_inv_id,Category.comp_id]

lemma via_comp (a : F ⋙ L ≅ L ⋙ J) (f : L.obj A ⟶ L.obj B') (g : L.obj B' ⟶ L.obj D) :
    via a (f ≫ g) = via a f ≫ via a g := by simp [via]

lemma pass_iso {X : B} (h : IsCGWH X) : IsIso (L.map (pass h)) := by
  rw [← oriented.choose_spec X h]
  infer_instance

end Descent
section Iterated
variable {A D : Seq.{0}} {X : B}
abbrev sigmaI (h : IsCGWH X) := (coords.free X h).hom

def adv (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D) :
    L.obj (Free (suspension X) (sc h)) ⟶ L.obj (T.obj D) := L.map (pass h) ≫ tMap f

def sus (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D) :
    L.obj (Free (suspension X) (sc h)) ⟶ L.obj (CentralSpec.Periodic.S.obj D) :=
  L.map (sigmaI h) ≫ sMap f

lemma free_orientation : FreeOrientation coords := by
  intro X h
  change L.map (sigmaI h) ≫ (coords.src.app (Free X h)).hom =
    L.map (pass h) ≫ (coords.tgt.app (Free X h)).hom
  rw [← oriented.choose_spec X h,Category.assoc]
  rfl

lemma adv_eq (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D) :
    adv h f = L.map (sigmaI h) ≫ (coords.src.app (Free X h)).hom ≫
      coords.E.functor.map f ≫ (coords.tgt.app D).inv := by
  have n := free_orientation X h
  rw [← Category.assoc,n,Category.assoc]
  rfl

lemma adv_inj (h : IsCGWH X) (f g : L.obj (Free X h) ⟶ L.obj D)
    (e : adv h f = adv h g) : f = g := by
  have := pass_iso h
  unfold adv tMap via at e
  apply coords.E.functor.map_injective
  exact (cancel_mono (coords.tgt.app D).inv).mp
    ((cancel_epi (coords.tgt.app _).hom).mp ((cancel_epi (L.map (pass h))).mp e))

lemma adv_comp (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj A) (g : L.obj A ⟶ L.obj D) :
    adv h (f ≫ g) = adv h f ≫ tMap g := by
  unfold adv tMap
  rw [via_comp,Category.assoc]

lemma sus_comp (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj A) (g : L.obj A ⟶ L.obj D) :
    sus h (f ≫ g) = sus h f ≫ sMap g := by
  unfold sus sMap
  rw [via_comp,Category.assoc]

lemma adv_two (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D) :
    adv (sc h) (adv h f) ≫ (unshift coords D).hom = sus (sc h) (sus h f) := by
  rw [adv_eq,adv_eq]
  simp [unshift,two,sus,sMap,via,Category.assoc]


/-- Identify four forward shifts with four suspensions in two blocks. -/
def four (V : Seq.{0}) : L.obj (Second.obj (Second.obj V)) ≅ L.obj (Fourth.obj V) :=
  two coords (Second.obj V) ≪≫
    coords.E.functor.mapIso (coords.E.functor.mapIso (unshift coords V)) ≪≫
    (coords.E.functor.mapIso (coords.src.app (CentralSpec.Periodic.S.obj (CentralSpec.Periodic.S.obj V)))).symm ≪≫
    (coords.src.app (CentralSpec.Periodic.S.obj (CentralSpec.Periodic.S.obj (CentralSpec.Periodic.S.obj V)))).symm

lemma four_hom (D : Seq.{0}) : (four D).hom =
    (unshift coords (Second.obj D)).hom ≫ sMap (sMap (unshift coords D).hom) := by
  simp [four,unshift,sMap,via,Category.assoc]

abbrev adv2 (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D) := adv (sc h) (adv h f)
abbrev sus2 (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D) := sus (sc h) (sus h f)

lemma four_act (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D) :
    adv2 (sc (sc h)) (adv2 h f) ≫ (four D).hom = sus2 (sc (sc h)) (sus2 h f) := by
  unfold adv2 sus2
  erw [four_hom,← Category.assoc,adv_two (sc (sc h)) (adv2 h f),← sus_comp,← sus_comp,adv_two]

lemma twice_shift (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D) :
    advance coords D 1 (sc h) (advance coords D 0 h f) = adv2 h f := by
  unfold adv2
  rw [adv_eq,adv_eq]
  simp only [advance,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,eqToIso.hom]
  erw [show eqToHom (coords.next D 0) = 𝟙 (T.obj D) from rfl,
       show eqToHom (coords.next D 1) = 𝟙 (Second.obj D) from rfl,
       L.map_id,L.map_id,Category.comp_id,Category.comp_id]
  rfl

lemma period_via (P : Period) (f : L.obj A ⟶ L.obj D) :
    via P.β f = tMap (tMap f) :=
  (via_unique P.β (block coords.tgt coords.tgt) f).trans (via_block coords.tgt coords.tgt f)

lemma strict_test (P : Period) (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D)
    (r : L.obj (Free (PeriodicSpec.twice X) (sc (sc h))) ⟶ L.obj D)
    (g : Fourth.obj D ⟶ Second.obj D)
    (hg : sus2 (sc (sc h)) (sus2 h f) ≫ L.map g = adv2 (sc (sc h)) r) :
    (P.R.functor ⋙ P.A.functor).map
      (advance coords D 1 (sc h) (advance coords D 0 h f)) ≫
        (P.β.app (Second.obj D)).inv ≫ (four D).hom ≫ L.map g =
    (P.R.functor ⋙ P.A.functor).map r ≫ (P.β.app D).inv := by
  rw [twice_shift]
  apply (cancel_epi (P.β.app (Free (PeriodicSpec.twice X) (sc (sc h)))).hom).mp
  have sq : via P.β (adv2 h f) ≫ (four D).hom ≫ L.map g = via P.β r := by
    rw [period_via,period_via]
    have := pass_iso (sc (sc h))
    have := pass_iso (sc (sc (sc h)))
    rw [← four_act,Category.assoc] at hg
    have expandAdv {Z : Seq.{0}} (x : L.obj (Free (PeriodicSpec.twice X) (sc (sc h))) ⟶ L.obj Z) :
        adv2 (sc (sc h)) x = L.map (pass (sc (sc (sc h)))) ≫
          via coords.tgt (L.map (pass (sc (sc h)))) ≫ tMap (tMap x) := by
      unfold adv2 adv tMap
      rw [via_comp]
    erw [expandAdv (adv2 h f),expandAdv r,Category.assoc,Category.assoc] at hg
    have : IsIso (via coords.tgt (L.map (pass (sc (sc h))))) := by unfold via; infer_instance
    exact (cancel_epi (via coords.tgt (L.map (pass (sc (sc h)))))).mp
      ((cancel_epi (L.map (pass (sc (sc (sc h)))))).mp hg)
  simp only [via,Category.assoc] at sq
  exact sq
end Iterated

section FreeTest
variable {X : B} {D A : Seq.{0}}
abbrev quadSpace (X : B) := PeriodicSpec.twice (PeriodicSpec.twice X)
abbrev sc2 (h : IsCGWH X) := sc (sc h)
abbrev sc4 (h : IsCGWH X) := sc2 (sc2 h)
def si2 (h : IsCGWH X) : Free (PeriodicSpec.twice X) (sc2 h) ≅ CentralSpec.Periodic.S.obj (CentralSpec.Periodic.S.obj (Free X h)) :=
  coords.free _ (sc h) ≪≫ CentralSpec.Periodic.S.mapIso (coords.free _ h)
def si4 (h : IsCGWH X) : Free (quadSpace X) (sc4 h) ≅ Fourth.obj (Free X h) :=
  si2 (sc2 h) ≪≫ (CentralSpec.Periodic.S ⋙ CentralSpec.Periodic.S).mapIso (si2 h)

lemma sus4_formula (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D) :
    sus2 (sc2 h) (sus2 h f) = L.map (si4 h).hom ≫ sMap (sMap (sMap (sMap f))) := by
  simp only [sus2,sus,sigmaI,sMap,via_comp,via_map,si4,si2,Iso.trans_hom,
    Functor.mapIso_hom,Functor.comp_map,Functor.map_comp,Category.assoc]

lemma map_iso (F : Seq.{0} ⥤ Seq.{0}) {J : C ⥤ C} (a : F ⋙ L ≅ L ⋙ J)
    (f : A ⟶ D) [IsIso (L.map f)] : IsIso (L.map (F.map f)) := by
  rw [← via_map a]
  unfold via
  infer_instance

def rotate5 (h : IsCGWH X) :
    Free (quadSpace (suspension X)) (sc4 (sc h)) ⟶ Free (suspension (quadSpace X)) (sc (sc4 h)) :=
  ⟨suspensionSpectrumExtension
    (((T.map (si4 h).inv).hom.level 0).comp
      (((si4 (sc h)).hom ≫ Fourth.map (pass h)).hom.level 0))⟩

lemma rotate5_eq (h : IsCGWH X) :
    rotate5 h ≫ pass (sc4 h) = (si4 (sc h)).hom ≫ Fourth.map (pass h) ≫ T.map (si4 h).inv := by
  apply ObjectProperty.hom_ext convenientStages
  apply (suspensionSpectrumStrictAdjunction _ _).injective
  rfl

abbrev sus4 (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D) :=
  sus2 (sc2 h) (sus2 h f)

lemma rotate_pass (h : IsCGWH X) :
    L.map (rotate5 h) ≫ L.map (pass (sc4 h)) =
      L.map (si4 (sc h)).hom ≫ L.map (Fourth.map (pass h)) ≫ L.map (T.map (si4 h).inv) := by
  rw [← L.map_comp,rotate5_eq,L.map_comp,L.map_comp]

lemma rotate_iso (h : IsCGWH X) : IsIso (L.map (rotate5 h)) := by
  have := pass_iso h
  have := pass_iso (sc4 h)
  have hi : IsIso (L.map (Fourth.map (pass h))) :=
    map_iso Fourth (block coords.src (block coords.src (block coords.src coords.src))) _
  have hc : IsIso (L.map (rotate5 h) ≫ L.map (pass (sc4 h))) := by
    rw [rotate_pass]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (L.map (pass (sc4 h)))

lemma rotate_adv (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D) :
    L.map (rotate5 h) ≫ adv (sc4 h) (sus4 h f) = sus4 (sc h) (adv h f) := by
  unfold sus4
  rw [sus4_formula,sus4_formula]
  unfold adv
  rw [← Category.assoc,rotate_pass]
  have switch : tMap (sMap (sMap (sMap (sMap f)))) =
      sMap (sMap (sMap (sMap (tMap f)))) := by rw [ts,ts,ts,ts]
  have cancel : L.map (T.map (si4 h).inv) ≫ L.map (T.map (si4 h).hom) = 𝟙 _ := by
    rw [← L.map_comp,← T.map_comp,Iso.inv_hom_id,T.map_id,L.map_id]
  simp only [sMap,tMap,via_comp,via_map,Category.assoc]
  unfold tMap sMap at switch
  erw [← Category.assoc (L.map (T.map (si4 h).inv)),cancel,Category.id_comp,switch]
  rfl

def push (h : IsCGWH X) (f : Free X h ⟶ D) :
    Free (suspension X) (sc h) ⟶ T.obj D := pass h ≫ T.map f

lemma push_map (h : IsCGWH X) (f : Free X h ⟶ D) :
    adv h (L.map f) = L.map (push h f) := by
  unfold adv tMap push
  rw [via_map,L.map_comp]

lemma level_test (h : IsCGWH X) (f : L.obj (Free X h) ⟶ L.obj D)
    (r : L.obj (Free (PeriodicSpec.twice X) (sc2 h)) ⟶ L.obj D) (g : Fourth.obj D ⟶ Second.obj D)
    (a : Free (suspension X) (sc h) ⟶ T.obj D)
    (b : Free (suspension (PeriodicSpec.twice X)) (sc (sc2 h)) ⟶ T.obj D)
    (ha : adv h f = L.map a) (hb : adv (sc2 h) r = L.map b)
    (ht : L.map ((si4 (sc h)).hom ≫ Fourth.map a ≫ T.map g) =
      L.map (rotate5 h ≫ push (sc4 h) (push (sc (sc2 h)) b))) :
    sus4 h f ≫ L.map g = adv2 (sc2 h) r := by
  have := rotate_iso h
  have := pass_iso (sc4 h)
  apply adv_inj (sc4 h)
  apply (cancel_epi (L.map (rotate5 h))).mp
  rw [adv_comp,← Category.assoc,rotate_adv,ha]
  unfold adv2
  erw [hb,push_map,push_map]
  unfold sus4
  rw [sus4_formula]
  simp only [sMap,tMap,via_map,Functor.map_comp,Category.assoc] at ht ⊢
  exact ht

end FreeTest
set_option maxHeartbeats 400000
section Geometry
variable {X : B} {D : Seq.{0}}
abbrev domain5 (X : B) := quadSpace (suspension X)

lemma on_free {h : IsCGWH X} (f g : Free X h ⟶ D)
    (e : (f.hom.level 0).hom.HomotopicRel (g.hom.level 0).hom {X.point}) :
    L.map f = L.map g := by
  have a (k : Free X h ⟶ D) :
      k = ⟨suspensionSpectrumExtension (k.hom.level 0)⟩ := by
    apply ObjectProperty.hom_ext convenientStages
    apply (suspensionSpectrumStrictAdjunction _ _).injective
    rfl
  rw [a f,a g]
  obtain ⟨H⟩ := e
  exact localized_maps_eq_of_homotopy (suspensionSpectrumExtensionHomotopy H)

lemma si2_zero (h : IsCGWH X) (x : PeriodicSpec.twice X) : (si2 h).hom.hom.level 0 x = x := by
  change suspMap ((coords.free X h).hom.hom.level 0)
    ((coords.free (suspension X) (sc h)).hom.hom.level 0 x) = x
  erw [coords.orientation]
  refine Quot.inductionOn x ?_
  rintro ⟨t,z⟩
  exact congrArg (suspMk (suspension X) t) (coords.orientation X h z)

lemma si4_zero (h : IsCGWH X) (x : quadSpace X) : (si4 h).hom.hom.level 0 x = x := by
  change suspMap (suspMap ((si2 h).hom.hom.level 0))
    ((si2 (sc2 h)).hom.hom.level 0 x) = x
  erw [si2_zero]
  refine Quot.inductionOn x ?_
  rintro ⟨t,z⟩
  refine Quot.inductionOn z ?_
  rintro ⟨u,w⟩
  exact congrArg (fun v => suspMk _ t (suspMk (PeriodicSpec.twice X) u v)) (si2_zero h w)

def five (X : B) (a b c d e : I) (x : X) : domain5 X :=
  suspMk _ a (suspMk _ b (suspMk _ c (suspMk _ d (suspMk X e x))))

lemma rot_eval (h : IsCGWH X) (a b c d e : I) (x : X) :
    (rotate5 h).hom.level 0 (five X a b c d e x) = five X e a b c d x := by
  have val : (si4 h).hom.hom.level 1 (five X e a b c d x) = five X a b c d e x := by
    have E := (si4 h).hom.hom.commute 0 e (suspend4 X ![a,b,c,d] x)
    exact E.trans (congrArg (fun z : quadSpace X =>
      (Fourth.obj (Free X h)).obj.structureMap 0 (suspMk _ e z))
      (si4_zero h (suspend4 X ![a,b,c,d] x)))
  have i := congrArg (fun f : Free (quadSpace X) (sc4 h) ⟶ Free (quadSpace X) (sc4 h) =>
      f.hom.level 1 (five X e a b c d x)) (si4 h).hom_inv_id
  exact (congrArg (fun z : domain5 X => (si4 h).inv.hom.level 1 ((Fourth.map (pass h)).hom.level 0 z))
      (si4_zero (sc h) (five X a b c d e x))).trans
    ((congrArg ((si4 h).inv.hom.level 1) val.symm).trans i)

abbrev a1 (D : Seq.{0}) (h : IsCGWH X) (a : BasedMap X (zeroModel D)) :=
  PeriodicK.extend (hx := h) (W := T.obj D) a

def left5 (h : IsCGWH X) (f : Fourth.obj D ⟶ Second.obj D)
    (a : BasedMap X (zeroModel D)) :
    Free (domain5 X) (sc4 (sc h)) ⟶ T.obj (Second.obj D) :=
  (si4 (sc h)).hom ≫ Fourth.map (a1 D h a) ≫ T.map f

def right5 (h : IsCGWH X) (b : BasedMap (PeriodicSpec.twice X) (zeroModel D)) :
    Free (domain5 X) (sc4 (sc h)) ⟶ T.obj (Second.obj D) :=
  rotate5 h ≫ push (sc4 h) (push (sc (sc2 h)) (a1 D (sc2 h) b))

open JointGeometry.CWReplacement.Specs (asPath)

lemma left5_eval (h : IsCGWH X) (f : Fourth.obj D ⟶ Second.obj D)
    (k : BasedMap X (zeroModel D)) (a b c d e : I) (x : X) :
    (left5 h f k).hom.level 0 (five X a b c d e x) =
      f.hom.level 1 (suspend4 _ ![a,b,c,d] (asPath (k x) e)) := by
  exact congrArg (fun z : domain5 X => f.hom.level 1 ((Fourth.map (a1 D h k)).hom.level 0 z))
    (si4_zero (sc h) (five X a b c d e x))

lemma right5_eval (h : IsCGWH X) (k : BasedMap (PeriodicSpec.twice X) (zeroModel D))
    (a b c d e : I) (x : X) :
    (right5 h k).hom.level 0 (five X a b c d e x) =
      D.obj.structureMap 2 (suspMk _ e (D.obj.structureMap 1 (suspMk _ a
        (asPath (k (suspMk _ c (suspMk X d x))) b)))) := by
  exact congrArg ((push (sc4 h) (push (sc (sc2 h)) (a1 D (sc2 h) k))).hom.level 0)
    (rot_eval h a b c d e x)

lemma ext_move {Z : Seq.{0}} (h : IsCGWH X) (j : D ⟶ Z) (a : BasedMap X (zeroModel D)) :
    a1 D h a ≫ T.map j = a1 Z h ((onZero j).comp a) := by
  apply ObjectProperty.hom_ext convenientStages
  apply (suspensionSpectrumStrictAdjunction _ _).injective
  apply BasedMap.ext
  intro x
  exact Quot.inductionOn x fun _ => rfl

lemma left_move {Z : Seq.{0}} (h : IsCGWH X) (j : D ⟶ Z)
    (f : Fourth.obj D ⟶ Second.obj D) (g : Fourth.obj Z ⟶ Second.obj Z)
    (sq : f ≫ Second.map j = Fourth.map j ≫ g) (a : BasedMap X (zeroModel D)) :
    left5 h f a ≫ T.map (Second.map j) = left5 h g ((onZero j).comp a) := by
  unfold left5
  rw [Category.assoc,Category.assoc,← T.map_comp,sq,T.map_comp,← ext_move,
    Fourth.map_comp,Category.assoc]
  rfl

lemma right_move {Z : Seq.{0}} (h : IsCGWH X) (j : D ⟶ Z)
    (b : BasedMap (PeriodicSpec.twice X) (zeroModel D)) :
    right5 h b ≫ T.map (Second.map j) = right5 h ((onZero j).comp b) := by
  unfold right5 push
  rw [← ext_move]
  simp only [Second,Functor.comp_map,Functor.map_comp,Category.assoc]
end Geometry

set_option maxHeartbeats 2400000

lemma reverse_nat {A D : Seq.{0}} (f : A ⟶ D) :
    (reverseLevels A).hom ≫ Fourth.map f = Fourth.map f ≫ (reverseLevels D).hom := by
  have eq : reverseTwo A ≫ (CentralSpec.Periodic.S ⋙ CentralSpec.Periodic.S).map f =
      (CentralSpec.Periodic.S ⋙ CentralSpec.Periodic.S).map f ≫ reverseTwo D := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro i x
    refine Quot.inductionOn x ?_
    rintro ⟨t,z⟩
    exact Quot.inductionOn z fun _ => rfl
  have e := congrArg (CentralSpec.Periodic.S ⋙ CentralSpec.Periodic.S).map eq
  rw [Functor.map_comp,Functor.map_comp] at e
  exact e

lemma fs {X : B} (hx : FiniteBased X) : FiniteBased (suspension X) :=
  PeriodicK.suspendedFinite hx 1

def firstStage (q : ℤ) := (q.toNat+1)/2
def depth (q : ℤ) := (2 * (firstStage q : ℤ) - q).toNat
lemma index (q : ℤ) : q + depth q = 2 * (firstStage q : ℤ) := by
  unfold depth firstStage; omega
lemma ok {q : ℤ} {j n : ℕ} (w : q + n = 2 * (j : ℤ)) : Valid q n := by
  unfold Valid; omega

section
variable {V : Seq.{0}} [Preadditive C]

structure Layer (V : Seq.{0}) [Preadditive C] (q : ℤ) (n : ℕ) where
  iso : ∀ X : B, FiniteBased X → ∀ h, G n X ≃+ PeriodicSpec.Maps V X h q
  nat : ∀ {X Y : B} hx hy h k (f : BasedMap X Y) z,
    iso X hx h (atN (niceF hx) (niceF hy) f n z) =
      L.map (fm h k f) ≫ iso Y hy k z

def baseLayer (z : PeriodicK.Slice V 0 0) (q : ℤ)
    (i : L.obj (convenientShift q V) ≅ L.obj V) : Layer V q 0 where
  iso X hx h := (z.r X hx h).trans (PeriodicK.changeTarget i.symm)
  nat {X Y} hx hy h k f y := by
    have p := rp_ind (niceF hx) (niceF hy) f
    obtain ⟨r,hr,eq⟩ := p
    have a := z.nat X Y hx hy h k f y (atN (niceF hx) (niceF hy) f 0 y)
      ⟨r,hr,(eq y).symm⟩
    simp only [AddEquiv.trans_apply,PeriodicK.changeTarget,AddEquiv.coe_mk,Iso.homCongr_apply,
      Iso.refl_inv,Category.id_comp]
    exact (congrArg (· ≫ i.symm.hom) a).trans (Category.assoc _ _ _)

variable [stableShiftEquivalence.{0}.functor.Additive]

def step (V : Seq.{0}) (q : ℤ) {X : B} (h : IsCGWH X) :
    PeriodicSpec.Maps V X h q ≃+ PeriodicSpec.Maps V (suspension X) (sc h) (q+1) := by
  let e := stableShiftEquivalence.{0}
  let i := L.mapIso (coords.free X h) ≪≫ coords.src.app (Free X h)
  let j := (coords.tgt.app (convenientShift q V)).symm ≪≫ L.mapIso (eqToIso (coords.next V q))
  refine { toEquiv := e.fullyFaithfulFunctor.homEquiv.trans (i.symm.homCongr j)
           map_add' := ?_ }
  intro a b
  change i.hom ≫ stableShiftEquivalence.functor.map (a+b) ≫ j.hom =
    i.hom ≫ stableShiftEquivalence.functor.map a ≫ j.hom +
    i.hom ≫ stableShiftEquivalence.functor.map b ≫ j.hom
  rw [Functor.map_add,Preadditive.add_comp,Preadditive.comp_add]

lemma advance_eq (q : ℤ) {X : B} (h : IsCGWH X) (a : PeriodicSpec.Maps V X h q) :
    advance coords V q h a = step V q h a := by
  unfold advance
  rw [← Category.assoc]
  rfl

lemma step_nat (V : Seq.{0}) (q : ℤ) {X Y : B} (h : IsCGWH X) (k : IsCGWH Y)
    (f : BasedMap X Y) (a : PeriodicSpec.Maps V Y k q) :
    step V q h (L.map (fm h k f) ≫ a) =
      L.map (fm (sc h) (sc k) (suspMap f)) ≫ step V q k a := by
  rw [← advance_eq,← advance_eq]
  unfold advance
  have nat : (coords.src.app (Free X h)).hom ≫ coords.E.functor.map (L.map (fm h k f)) =
      L.map (CentralSpec.Periodic.S.map (fm h k f)) ≫ (coords.src.app (Free Y k)).hom :=
    (coords.src.hom.naturality (fm h k f)).symm
  rw [Functor.map_comp,Category.assoc,← Category.assoc (coords.src.app _).hom,nat,
    Category.assoc,← Category.assoc,← Category.assoc (L.map (fm _ _ (suspMap f))),
    ← L.map_comp,← L.map_comp]
  erw [PeriodicK.SI_nat Triangles.freeCofiber]
  rfl

def descend (q : ℤ) {n : ℕ} (l : Layer V (q+1) n) : Layer V q (n+1) where
  iso X hx h := (l.iso _ (fs hx) (sc h)).trans (step V q h).symm
  nat {X Y} hx hy h k f y := by
    apply (step V q h).injective
    rw [AddEquiv.trans_apply,AddEquiv.apply_symm_apply,step_nat,
      AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
    exact l.nat (fs hx) (fs hy) (sc h) (sc k) (suspMap f) y

variable (P : Period) (b : L.obj V ≅ P.R.functor.obj (L.obj V)) (z : PeriodicK.Slice V 0 0)

def layer (j : ℕ) : ∀ n : ℕ, ∀ q : ℤ, q + n = 2 * (j : ℤ) → Layer V q n
  | 0, q, e => baseLayer z q (by
      have a : q = 2 * (j : ℤ) := by omega
      exact L.mapIso (eqToIso (congrArg (fun u => convenientShift u V) a)) ≪≫ powers coords V P b j)
  | n+1, q, _ => descend q (layer j n (q+1) (by omega))

def iso : IsoFamily V := fun q X hx h =>
  (chart X (niceF hx) q _ (ok (index q))).symm.trans
    ((layer P b z _ _ _ (index q)).iso X hx h)

def stages (E : IsoFamily V) : Stages V := fun q _j n w X hx h =>
  (chart X (niceF hx) q n (ok w)).trans (E q X hx h)

lemma initial (q : ℤ) (j n : ℕ) (w : q + n = 2 * (j : ℤ)) (small : j = 0 ∨ n < 2)
    (X : B) hx h :
    stages (iso P b z) q j n w X hx h = (layer P b z j n q w).iso X hx h := by
  have hj : j = firstStage q := by unfold firstStage; omega
  have hn : n = depth q := by unfold depth; unfold firstStage at *; omega
  subst j n
  apply AddEquiv.ext
  intro a
  simp only [stages,iso,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]

lemma iso_nat (q : ℤ) {X Y : B} hx hy h k l o (f : BasedMap X Y) a :
    iso P b z q X hx h (maps q l o f a) = L.map (fm h k f) ≫ iso P b z q Y hy k a := by
  obtain ⟨y,rfl⟩ := (chart Y (niceF hy) q _ (ok (index q))).surjective a
  erw [maps_chart raise commutes q l o f _ (ok (index q))]
  simp only [iso,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  exact (layer P b z _ _ _ (index q)).nat hx hy h k f y

lemma atEven (j : ℕ) (X : B) hx h a :
    (layer P b z j 0 (2*(j : ℤ)) (by simp)).iso X hx h a ≫ (powers coords V P b j).hom =
      z.r X hx h a := by
  simp [layer,baseLayer,PeriodicK.changeTarget,Iso.homCongr_apply]
  rfl

lemma atOrigin (X : B) hx h :
    (layer P b z 0 0 0 rfl).iso X hx h = z.r X hx h := by
  apply AddEquiv.ext
  intro a
  have e := atEven P b z 0 X hx h a
  change (layer P b z 0 0 0 rfl).iso X hx h a ≫ (powers coords V P b 0).hom = _ at e
  simp [powers] at e
  exact e

def denominator (j : ℕ) (q : ℤ) (w : q = 2 * (j : ℤ)) :
    L.obj (convenientShift q V) ≅ L.obj V :=
  L.mapIso (eqToIso (congrArg (fun u => convenientShift u V) w)) ≪≫ powers coords V P b j

lemma layer_zero (j : ℕ) (q : ℤ) (w : q + (0 : ℕ) = 2 * (j : ℤ)) X hx h x :
    (layer P b z j 0 q w).iso X hx h x ≫ (denominator P b j q (by omega)).hom =
      z.r X hx h x := by
  have eq : q = 2 * (j : ℤ) := by omega
  subst q
  simpa [denominator] using atEven P b z j X hx h x

omit [Preadditive C] [stableShiftEquivalence.functor.Additive] in
lemma collapseTwo (W Y A B' : Seq.{0}) (e : T.obj W = Y) (d : T.obj Y = A)
    (f : A = B') (g : Second.obj W = B') {M : C}
    (r : coords.E.functor.obj (coords.E.functor.obj (L.obj W)) ⟶ M) :
    coords.E.functor.map (coords.tgt.app W).inv ≫
      coords.E.functor.map (L.map (eqToHom e)) ≫
      (coords.tgt.app Y).inv ≫ L.map (eqToHom d) ≫ L.map (eqToHom f) ≫
      L.map (eqToHom g.symm) ≫ (two coords W).hom ≫ r = r := by
  subst Y A B'
  simp [two,← Functor.map_comp_assoc]

omit [Preadditive C] [stableShiftEquivalence.functor.Additive] in
lemma twice_denominator (j : ℕ) (q : ℤ) (w : q = 2 * (j : ℤ))
    (X : B) h (x : PeriodicSpec.Maps V X h q) :
    advance coords V (q+1) (sc h) (advance coords V q h x) ≫
      (denominator P b (j+1) (q+1+1) (by omega)).hom =
    advance coords V 1 (sc h) (advance coords V 0 h
      (show PeriodicSpec.Maps V X h 0 from x ≫ (denominator P b j q w).hom)) ≫
        (factor coords V P b).hom := by
  subst q
  simp only [advance,denominator,powers,Iso.trans_hom,Iso.symm_hom,
    Functor.mapIso_hom,eqToIso.hom,Functor.map_comp,Category.assoc]
  rw [collapseTwo]
  simp [two]
  rfl
  change T.obj (T.obj (convenientShift (2 * (j : ℤ)) V)) = _
  rw [coords.next,coords.next]
  congr 1

def BottSquare : Prop :=
  ∀ X hx h x, advance coords V 1 (sc h) (advance coords V 0 h (z.r X hx h x)) ≫
    (factor coords V P b).hom =
    z.r _ (fs (fs hx)) (sc (sc h)) (raise X (niceF hx) 0 x)

omit [Preadditive C] [stableShiftEquivalence.functor.Additive] in
lemma strict_factor (g : Fourth.obj V ⟶ Second.obj V) (hg : Suspended P g b.hom) :
    (P.R.functor ⋙ P.A.functor).map (factor coords V P b).hom =
      (P.β.app (Second.obj V)).inv ≫ (four V).hom ≫ L.map ((reverseLevels V).hom ≫ g) ≫ (P.β.app V).hom := by
  unfold factor
  rw [Functor.preimageIso_hom,Functor.map_preimage]
  unfold Suspended at hg
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,hg,four,Functor.map_comp,Category.assoc]
  rw [show P.α.inv.app V = (P.α.app V).inv from rfl,Iso.hom_inv_id_assoc]
  rfl

/-- Test the strict map on a double suspension of the representative,
before taking any inverse Bott powers. -/
def StrictSquare (g : Fourth.obj V ⟶ Second.obj V) : Prop :=
  ∀ X hx h x,
    (P.R.functor ⋙ P.A.functor).map
      (advance coords V 1 (sc h) (advance coords V 0 h (z.r X hx h x))) ≫
        (P.β.app (Second.obj V)).inv ≫ (four V).hom ≫ L.map g =
    (P.R.functor ⋙ P.A.functor).map
      (z.r _ (fs (fs hx)) (sc (sc h)) (raise X (niceF hx) 0 x)) ≫ (P.β.app V).inv

omit [stableShiftEquivalence.functor.Additive] in
lemma square_of_strict (g : Fourth.obj V ⟶ Second.obj V) (hg : Suspended P g b.hom)
    (h : StrictSquare P z ((reverseLevels V).hom ≫ g)) : BottSquare P b z := by
  intro X hx k x
  apply (P.R.functor ⋙ P.A.functor).map_injective
  rw [Functor.map_comp,strict_factor P b g hg]
  simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using
    congrArg (· ≫ (P.β.app V).hom) (h X hx k x)

lemma up_layer q j n w v X hx h x :
    advance coords V q h ((layer P b z j (n+1) q w).iso X hx h x) =
      (layer P b z j n (q+1) v).iso _ (fs hx) (sc h) x := by
  rw [advance_eq,layer]
  exact AddEquiv.apply_symm_apply _ _

lemma layer_transition (hs : BottSquare P b z) (j n : ℕ) (q : ℤ)
    (w : q + n = 2 * (j : ℤ)) (v : q + ((n+2 : ℕ) : ℤ) = 2 * ((j+1 : ℕ) : ℤ))
    X hx h x :
    (layer P b z (j+1) (n+2) q v).iso X hx h (raise X (niceF hx) n x) =
      (layer P b z j n q w).iso X hx h x := by
  induction n generalizing q X with
  | zero =>
    have a : q = 2 * (j : ℤ) := by omega
    apply (step V q h).injective
    apply (step V (q+1) (sc h)).injective
    apply (cancel_mono (denominator P b (j+1) (q+1+1) (by omega)).hom).mp
    rw [← advance_eq,← advance_eq,← advance_eq,← advance_eq,
      twice_denominator P b j q a X h ((layer P b z j 0 q w).iso X hx h x)]
    erw [layer_zero P b z,hs X hx h x,
      up_layer P b z q (j+1) 1 v (by omega),
      up_layer P b z (q+1) (j+1) 0 _ (by omega),layer_zero P b z]
  | succ n ih =>
    apply (step V q h).injective
    rw [← advance_eq,← advance_eq,up_layer P b z q (j+1) (n+2) v (by omega),
      up_layer P b z q j n w (by omega)]
    exact ih (q+1) (by omega) (by omega) _ (fs hx) (sc h) x

lemma all_layers (hs : BottSquare P b z) (q : ℤ) (j n : ℕ) (w : q + n = 2 * (j : ℤ))
    (X : B) hx h :
    stages (iso P b z) q j n w X hx h = (layer P b z j n q w).iso X hx h := by
  induction j generalizing n with
  | zero => exact initial P b z q 0 n w (.inl rfl) X hx h
  | succ j ih =>
    by_cases hn : n < 2
    · exact initial P b z q _ n w (.inr hn) X hx h
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    have a : q + k = 2 * (j : ℤ) := by omega
    apply AddEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := (raise X (niceF hx) k).surjective y
    rw [layer_transition P b z hs j k q a w,← ih k a]
    exact congrArg (iso P b z q X hx h) (extension.transition X (niceF hx) q k (ok a) (ok w) x)

variable {K : Connective} {U : Inversion K}

open JointGeometry.StableModels.Specs (suspensionSpectrumExtension)


omit [stableShiftEquivalence.functor.Additive] in
/-- Read the zero slice at positive level one, before spectrification. -/
lemma positive_extension (W : Bridge U) {X : B} (hx : FiniteBased X) (h : IsCGWH X)
    (r : G 0 X ≃+ PeriodicSpec.Maps U.Z X h 0) (hr : PeriodicK.AtZero W X h r)
    (a : G 0 X) (g : BasedMap X (zeroModel K.Y)) (hg : Displays W a g) :
    let j : Free (suspension X) (sc h) ⟶ T.obj (Free X h) :=
      ⟨suspensionSpectrumExtension (.id _)⟩
    L.map j ≫ PeriodicK.shiftHom (V := Free X h) (W := U.Z) (r a) =
      L.map (PeriodicK.extend (hx := h) (W := T.obj U.Z) (PeriodicSpec.image U g)) := by
  intro j
  let A := W.Q.obj U.Z
  let η := W.η.app U.Z
  let p := adjoint (A.obj.structureMap 0)
  obtain ⟨e,he,eq⟩ := hr
  obtain ⟨w,hw⟩ := (PeriodicK.weakPost hx.2.some p (W.omega _ 0)).2
    (post (onZero η) X (cls (PeriodicSpec.image U g)))
  obtain ⟨k,rfl⟩ := Quotient.exists_rep w
  have ha := eq a k ((he.1 a ((onZero W.h).comp g) hg _ (PeriodicK.zeroSquare W W.h g)).trans
    ((PeriodicK.zeroSquare W U.j g).trans hw.symm))
  have hi : IsIso (L.map η) := convenientStableEquivalence.Q_inverts _ (W.stable _)
  have hi' : IsIso (L.map (T.map η)) := by
    rw [← PeriodicK.shiftHom_map]
    unfold PeriodicK.shiftHom
    infer_instance
  apply (cancel_mono (L.map (T.map η))).mp
  have hc {B₁ B₂ B₃ : Seq.{0}} (u : L.obj B₁ ⟶ L.obj B₂) (v : B₂ ⟶ B₃) :
      PeriodicK.shiftHom u ≫ L.map (T.map v) = PeriodicK.shiftHom (u ≫ L.map v) := by
    rw [← PeriodicK.shiftHom_map]
    simp [PeriodicK.shiftHom]
  erw [Category.assoc,hc,ha,PeriodicK.shiftHom_map,← L.map_comp,← L.map_comp]
  have ho : Sequential.isOmegaSpectrum (T.obj A) := fun n => W.omega _ (n+1)
  obtain ⟨u,_,i,hu⟩ := PeriodicK.additiveLoopWithFormula Triangles.adjunction
    Triangles.freeCofiber h (fs hx).2.some (T.obj A) ho
  have heq := congrArg u hw
  change u (cls (p.comp k)) = u (cls ((onZero η).comp (PeriodicSpec.image U g))) at heq
  rw [hu,hu,L.map_comp,L.map_comp] at heq
  have : IsIso (L.map i.inv) := inferInstance
  apply (cancel_epi (L.map i.inv)).mp
  refine Eq.trans ?_ (heq.trans ?_)
  all_goals
    apply congrArg (L.map i.inv ≫ ·)
    apply congrArg L.map
    apply ObjectProperty.hom_ext convenientStages
    apply (suspensionSpectrumStrictAdjunction _ _).injective
    apply BasedMap.ext
    intro x
    exact Quot.inductionOn x fun _ => rfl

lemma spectral_of_square (W : Bridge U) (B₁ : L.obj U.Z ≅ P.R.functor.obj (L.obj U.Z))
    (Z : PeriodicK.Slice U.Z 0 0) (hz : ∀ X hx h, PeriodicK.AtZero W X h (Z.r X hx h))
    (y : StageCube K.Y 2 2)
    (hg : ∃ g : Fourth.obj U.Z ⟶ Second.obj U.Z, Suspended P g B₁.hom ∧
      ∃ m : PairingOn U.Z, OnCharts U m ∧
        ∀ i t x, g.hom.level i (suspend4 _ t x) = m i 2 x (U.j.hom.level 2 (y t)))
    (hs : BottSquare P B₁ Z) :
    Spectral W P B₁ y (stages (iso P B₁ Z)) (iso P B₁ Z) maps sigmaKU := by
  let E := iso P B₁ Z
  have up (q : ℤ) j n w v X hx hy h x :
      advance coords U.Z q h (stages E q j (n+1) w X hx h x) =
        stages E (q+1) j n v (suspension X) hy (sc h) x := by
    unfold E
    rw [all_layers P B₁ Z hs,all_layers P B₁ Z hs]
    exact up_layer P B₁ Z q j n w v X hx h x
  have sus (q : ℤ) X hx ht h l x :
      E (q+1) (suspension X) ht (sc h) (sigmaKU q X l x) =
        advance coords U.Z q h (E q X hx h x) := by
    have w : q + ((depth (q+1)+1 : ℕ) : ℤ) = 2 * (firstStage (q+1) : ℤ) := by
      have := index (q+1)
      omega
    obtain ⟨a,rfl⟩ := (chart X l q _ (ok w)).surjective x
    rw [extension.shift q X l (niceF ht) _ (ok w) (ok (index (q+1)))]
    exact (up q _ _ w (index (q+1)) X hx ht h a).symm
  refine ⟨hg,coords,free_orientation,⟨?_,?_,up,fun _ _ _ _ _ _ _ _ => rfl⟩,sus,?_⟩
  · intro X hx h
    rw [all_layers P B₁ Z hs,atOrigin]
    exact hz X hx h
  · intro j X hx h a
    rw [all_layers P B₁ Z hs,all_layers P B₁ Z hs,atOrigin]
    exact atEven P B₁ Z j X hx h a
  · intro q X Y hx hy h k l o a f x
    rw [iso_nat P B₁ Z _ hy (fs hx) k (sc h)]
    exact congrArg (L.map (fm k (sc h) f) ≫ ·) (sus q X hx (fs hx) h a x)

lemma normalize (W : Bridge U) (B₁ : L.obj U.Z ≅ P.R.functor.obj (L.obj U.Z))
    (Z : PeriodicK.Slice U.Z 0 0) (hz : ∀ X hx h, PeriodicK.AtZero W X h (Z.r X hx h)) :
    Normalized W P B₁ (stages (iso P B₁ Z)) := by
  refine ⟨coords,fun q j n w => (layer P B₁ Z j n q w).iso,?_,?_,?_,initial P B₁ Z⟩
  · intro X hx h
    dsimp only
    rw [atOrigin]
    exact hz X hx h
  · intro j X hx h a
    dsimp only
    rw [atOrigin]
    exact atEven P B₁ Z j X hx h a
  · intro q j n e e' X hx hy h a
    dsimp only
    rw [advance_eq,layer]
    exact AddEquiv.apply_symm_apply _ _

omit [stableShiftEquivalence.{0}.functor.Additive] in
lemma reps (W : Bridge U) (R : Stages U.Z)
    (hz : ∀ X hx h, PeriodicK.AtZero W X h (R 0 0 0 rfl X hx h)) : Representatives W R := by
  intro q j n e X hx h
  have hy := PeriodicK.suspendedFinite hx n
  obtain ⟨k,_⟩ := Triangles.adjunction _ hy.2.some
  let r := R q j n e X hx h
  let v := R 0 0 0 rfl _ hy k
  let f := r.symm.trans v
  have eq (x) : f (r x) = v x := congrArg v (r.symm_apply_apply x)
  refine ⟨hy,k,f,eq,?_⟩
  intro x g hg
  obtain ⟨u,hu,he⟩ := hz _ hy k
  let p := adjoint ((W.Q.obj U.Z).obj.structureMap 0)
  obtain ⟨a,ha⟩ := (PeriodicK.weakPost hy.2.some p (W.omega _ 0)).2
    (post (onZero (W.η.app U.Z)) _ (cls (PeriodicSpec.image U g)))
  obtain ⟨l,rfl⟩ := Quotient.exists_rep a
  refine ⟨l,ha,(congrArg (· ≫ L.map (W.η.app U.Z)) (eq x)).trans (he x l ?_)⟩
  exact (hu.1 x ((onZero W.h).comp g) hg _ (PeriodicK.zeroSquare W W.h g)).trans
    ((PeriodicK.zeroSquare W U.j g).trans ha.symm)

omit [stableShiftEquivalence.{0}.functor.Additive] in
lemma ops (E : IsoFamily V)
    (nat : ∀ q {X Y : B} hx hy h k l o (f : BasedMap X Y) a,
      E q X hx h (maps q l o f a) = L.map (fm h k f) ≫ E q Y hy k a)
    (a : Exterior)
    (ha : ∀ P Q q u i j v w l x y,
      a P Q q u (chart _ (nicePair P) q i v x) (chart _ (nicePair Q) u j w y) =
        chart _ (nicePair (prod P Q)) (q+u) (i+j) l (Products.ext compareK pullback multiply P Q i j x y)) :
    Operations (stages E) E maps sigmaKU a internal compareK pullback multiply := by
  refine ⟨nat,?_,?_,?_,?_⟩
  · intro q X Y hx hy h k f hf
    apply bijCompare (E q Y hy k).symm.toEquiv (E q X hx h).symm.toEquiv _
      (maps q (niceF hx) (niceF hy) f) _ (maps_excision q _ _ _ hf)
    intro x
    obtain ⟨z,rfl⟩ := (E q Y hy k).surjective x
    simp only [AddEquiv.toEquiv_eq_coe,AddEquiv.coe_toEquiv,AddEquiv.symm_apply_apply]
    exact (E q X hx h).symm_apply_eq.mpr (nat q hx hy h k _ _ f z).symm
  · refine ⟨fun q X hx h => ((E q X hx h).symm.trans (sigmaKU q X (niceF hx))).trans
        (E (q+1) _ (fs hx) (sc h)),?_,?_⟩
    · intro q j n w w' X hx hy h z
      simp only [stages,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
      exact congrArg (E (q+1) _ hy (sc h)) (extension.shift q X _ _ n (ok w) (ok w') z)
    · intro q X Y hx hy h k l o f z
      rw [nat _ hy (fs hx) k (sc h)]
      simp only [AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  · refine ⟨fun P Q q u hx hy hz h k l x y =>
        E (q+u) _ hz l (a P Q q u ((E q _ hx h).symm x) ((E u _ hy k).symm y)),?_⟩
    intro P Q q u hx hy hz h k l
    constructor
    · intros; simp only [AddEquiv.symm_apply_apply]
    · intro j i w t n v w' x y
      simp only [stages,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
      exact congrArg (E (q+u) _ hz l) (ha P Q q u i n (ok w) (ok v) (ok w') x y)
  · refine ⟨fun P q u hx h x y =>
        E (q+u) _ hx h (internal P q u ((E q _ hx h).symm x) ((E u _ hx h).symm y)),?_⟩
    intro P q u hx h
    constructor
    · intros; simp only [AddEquiv.symm_apply_apply]
    · intro j i w t n v w' x y
      simp only [stages,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
      exact congrArg (E (q+u) _ hx h) (internal_stage P q u i n (ok w) (ok v) (ok w') x y)

end

/-- Split the cube and descend its two blocks to the based smash. -/
lemma paired : SmashLaw times compareK pullback multiply := by
  intro P Q i n X Y _ _ _ _ M π
  let A := cube (prod P Q) (i+n)
  let d := ((ins P i).prodMap (ins Q n)).comp (split P Q i n)
  have sub : Set.MapsTo d A.sub M.sub := by
    intro u hu
    exact Or.imp (fun e => ins_sub P i e) (fun e => ins_sub Q n e) (splits P Q i n hu)
  obtain ⟨g,hg,eg⟩ := (cubeModel (prod P Q) (i+n)).lift (π.comp d) (space M).point
    (fun u hu => (spaceModel M).base _ (sub hu))
  let f : BasedMap (suspended (i+n) (space (prod P Q))) (space M) := ⟨g,eg⟩
  let k := rp (niceN (nicePair (prod P Q)) (i+n)) (nicePair M) f
  refine ⟨f,k,rp_ind _ _ f,hg,?_⟩
  intro x y
  let z := boxK (pt X) (pt Y) (single X x) (single Y y)
  refine ⟨z,?_,?_⟩
  · let c := coordMap (prod P Q) (i+n)
    have sq (u : A.space) : π (d u) = g (c (collapse A.sub A.closed u)) := by
      unfold c
      erw [coordMap_eq (prod P Q) (i+n) u.1 u.2]
      exact (hg u).symm
    have e : coordK (prod P Q) (i+n) (k z) = res A M d sub z := by
      apply Subtype.ext
      rw [coord_val,res_val A M d sub (g.comp c.hom) sq
        (by change _ = g (c (space A).point); rw [c.point_eq,eg])]
      change pb c.hom (pb g z.val) = _
      rw [pb_comp]
    apply (coordK (prod P Q) (i+n)).injective
    erw [ex_eq,map_zsmul,e,coord_res,coord_res,boxK_nat,res_comp]
    rfl
  · intro l a b hl ha hb
    have el := (BundleGroup.pull (ContinuousMap.fst : C(X × Y,X))).unique hl (pb_of _)
    have ea := (BundleGroup.pull (ContinuousMap.snd : C(X × Y,Y))).unique ha (pb_of _)
    have eb := (BundleGroup.pull π).unique hb (pb_of _)
    subst l a b
    change forgetR (prod (pt X) (pt Y)) (boxK _ _ (single X x) (single Y y)) = _
    rw [forget_mul,single_val,single_val]
    erw [times_eq,cross_nat,pb_comp]
    exact (pb_id (X := X × Y) _).symm

/-- Clear the common denominator before using stable suspension.
All zero-denominator stages are normalized by InitialData. -/
lemma boundary [Preadditive C] {K : Connective} {U : Inversion K}
    {W : Bridge U} {P : Period} {b : L.obj U.Z ≅ P.R.functor.obj (L.obj U.Z)}
    {D : Coordinates} {v : Stages U.Z} {E : IsoFamily U.Z}
    (hv : InitialData W P b (stages E) D v)
    (nat : ∀ q {X Y : B} hx hy h k l o (f : BasedMap X Y) a,
      E q X hx h (maps q l o f a) = L.map (fm h k f) ≫ E q Y hy k a) :
    BoundaryLaw D (stages E) E maps sigmaKU := by
  intro q j n w w' u v₀ v₁ X Y hx hs hy h k l o a f z
  obtain ⟨_,_,adv,init⟩ := hv
  obtain ⟨x,rfl⟩ := (chart X a q (n+1) (ok w)).surjective z
  have up : advance D U.Z u h (stages E u 0 (n+1) v₀ X hx h x) =
      stages E (u+1) 0 n v₁ (suspension X) hs (sc h) x := by
    rw [init _ _ _ _ (.inl rfl),init _ _ _ _ (.inl rfl)]
    exact adv _ _ _ _ _ _ _ _ _ _
  dsimp only
  rw [nat _ hy hs k (sc h),extension.shift q X a l n (ok w) (ok w')]
  change _ = L.map (fm k (sc h) f) ≫
    (((stages E _ _ _ v₁ _ hs (sc h)).symm.trans (stages E _ _ _ w' _ hs (sc h)))
      (advance D U.Z u h (((stages E _ _ _ w X hx h).symm.trans
        (stages E _ _ _ v₀ X hx h)) (stages E _ _ _ w X hx h x))))
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,up,
    AddEquiv.symm_apply_apply]
  rfl

/-- Compatibility on positive representatives. The square only
uses the zero slice and the strict level map, with no graded charts. -/
def StrictCalculation : Prop :=
  ∀ [_p : Preadditive C] [stableShiftEquivalence.{0}.functor.Additive]
    (K : Connective) (U : Inversion K) (cl : CentralSpec.Periodic.Classes) (P : Period)
    (y : StageCube K.Y 2 2) (f : Fourth.obj K.Y ⟶ Second.obj K.Y)
    (a : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y))
    (g : Fourth.obj U.Z ⟶ Second.obj U.Z) (W : Bridge U)
    (z : PeriodicK.Slice U.Z 0 0),
    Canonical cl → Bott (K := K) P cl y f a → U.f = K.b → Laurent U cl 1 →
    (∀ X hx h, PeriodicK.AtZero W X h (z.r X hx h)) →
    (∃ m : PairingOn U.Z, OnCharts U m ∧
      ∀ i t x, g.hom.level i (suspend4 _ t x) = m i 2 x (U.j.hom.level 2 (y t))) →
    f ≫ Second.map U.j = Fourth.map U.j ≫ g →
    StrictSquare P z ((reverseLevels U.Z).hom ≫ g)

section Parametric
variable {X Y : B}

abbrev Box5 (X : B) := Cube 5 × X
def rim5 (X : B) : Set (Box5 X) := {p | face p.1 ∨ p.2 = X.point}
def boxPoint (X : B) (z : Box5 X) : domain5 X :=
  five X (z.1 0) (z.1 1) (z.1 2) (z.1 3) (z.1 4) z.2

lemma model5 (X : B) [CompactSpace X] [T2Space X] :
    Model (cube (pt X) 5) (domain5 X) (boxPoint X) :=
  modelStep _ 4 (modelStep _ 3 (modelStep _ 2 (doubleModel X)))

def Deform (X Y : B) (p q : Box5 X → Y) : Prop :=
  ∃ f g : C(Box5 X,Y), ⇑f = p ∧ ⇑g = q ∧
    (∀ z ∈ rim5 X, f z = Y.point) ∧ f.HomotopicRel g (rim5 X)

variable {p q r : Box5 X → Y}
lemma Deform.trans (a : Deform X Y p q) (b : Deform X Y q r) : Deform X Y p r := by
  obtain ⟨f,g,hf,hg,e,H⟩ := a
  obtain ⟨g',k,hg',hk,_,K⟩ := b
  have eq : g = g' := ContinuousMap.ext (congrFun (hg.trans hg'.symm))
  subst g'
  exact ⟨f,k,hf,hk,e,H.trans K⟩

lemma deform_of (F : I × Box5 X → Y) (c : Continuous F)
    (a : ∀ z, F (0,z) = p z) (b : ∀ z, F (1,z) = q z)
    (e : ∀ t z, z ∈ rim5 X → F (t,z) = Y.point) : Deform X Y p q :=
  ⟨⟨_,c.comp (continuous_const.prodMk continuous_id : Continuous (fun z => ((0 : I),z)))⟩,
   ⟨_,c.comp (continuous_const.prodMk continuous_id : Continuous (fun z => ((1 : I),z)))⟩,
   funext a,funext b,e 0,⟨⟨⟨⟨F,c⟩,fun _ => rfl,fun _ => rfl⟩,
     fun t z h => (e t z h).trans (e 0 z h).symm⟩⟩⟩

lemma descend5 [CompactSpace X] [T2Space X] (f g : BasedMap (domain5 X) Y)
    (d : Deform X Y (fun z => f (boxPoint X z)) (fun z => g (boxPoint X z))) :
    f.hom.HomotopicRel g.hom {(domain5 X).point} := by
  obtain ⟨u,v,hu,hv,base,⟨H⟩⟩ := d
  let k : C(Box5 X,C(I,Y)) := (H.toHomotopy.toContinuousMap.comp ⟨Prod.swap,continuous_swap⟩).curry
  obtain ⟨l,hl,e⟩ := (model5 X).lift k (ContinuousMap.const I Y.point) (by
    intro z hz
    exact ContinuousMap.ext fun t => (H.eq_fst t hz).trans (base z hz))
  have ev (z : Box5 X) (t : I) : l (boxPoint X z) t = H (t,z) :=
    congrArg (fun a : C(I,Y) => a t) (hl z)
  have pt (t : I) : l (domain5 X).point t = Y.point :=
    congrArg (fun a : C(I,Y) => a t) e
  refine ⟨⟨⟨⟨fun z => l z.2 z.1,continuous_eval.comp
    ((l.continuous.comp continuous_snd).prodMk continuous_fst)⟩,?_,?_⟩,?_⟩⟩
  · intro x
    rcases (model5 X).onto x with h|⟨z,rfl⟩
    · subst x; exact (pt 0).trans f.point_eq.symm
    exact (ev z 0).trans ((H.apply_zero z).trans (congrFun hu z))
  · intro x
    rcases (model5 X).onto x with h|⟨z,rfl⟩
    · subst x; exact (pt 1).trans g.point_eq.symm
    exact (ev z 1).trans ((H.apply_one z).trans (congrFun hv z))
  · rintro t x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact (pt t).trans f.point_eq.symm

def exchange : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 1 3
def exchangeBox (X : B) (z : Box5 X) : Box5 X := (z.1 ∘ exchange,z.2)

/-- The two interval blocks have even length. Apply the cube sign
lemma with the based mapping space as target, retaining X as a parameter. -/
lemma exchange_even [CompactSpace X] [T2Space X] (f : BasedMap (domain5 X) Y) :
    Deform X Y (fun z => f (boxPoint X (exchangeBox X z))) (fun z => f (boxPoint X z)) := by
  let A := based {k : C(X,Y) // k X.point = Y.point}
    (⟨ContinuousMap.const X Y.point,rfl⟩)
  let m := model5 X
  let b : C(Box5 X,Y) := ⟨_,f.hom.continuous.comp m.cont⟩
  have base (z : Box5 X) (h : z ∈ rim5 X) : b z = Y.point :=
    (congrArg f (m.base z h)).trans f.point_eq
  let x : CubicalLoop 5 A :=
    ⟨⟨fun w => ⟨b.curry w,base (w,X.point) (.inr rfl)⟩,b.curry.continuous.subtype_mk _⟩,
      fun w hw => Subtype.ext (ContinuousMap.ext fun u => base (w,u) (.inl hw))⟩
  let y : CubicalLoop 5 A :=
    ⟨⟨fun w => x (w ∘ exchange),x.val.continuous.comp (continuous_pi fun i => continuous_apply _)⟩,
      by
        rintro w ⟨i,hi⟩
        exact GenLoop.boundary x _ ⟨exchange.symm i,by simpa using hi⟩⟩
  have e := KuCubeSigns.orientation A 5 exchange x y (fun _ => rfl)
  have he : exchange.sign = 1 := by
    rw [exchange,map_mul,Equiv.Perm.sign_swap (by decide),Equiv.Perm.sign_swap (by decide)]
    simp
  rw [ite_eq_left he] at e
  obtain ⟨H⟩ := (show GenLoop.Homotopic y x from Quotient.exact e)
  let F := fun z : I × Box5 X => (H (z.1,z.2.1)).val z.2.2
  have c : Continuous F := continuous_eval.comp ((continuous_subtype_val.comp
    (H.continuous.comp (continuous_fst.prodMk continuous_snd.fst))).prodMk continuous_snd.snd)
  apply deform_of F c
  · intro z
    exact congrArg (fun k : A => k.val z.2) (H.apply_zero z.1)
  · intro z
    exact congrArg (fun k : A => k.val z.2) (H.apply_one z.1)
  · rintro t ⟨w,u⟩ (hw|hu)
    · exact congrArg (fun k : A => k.val u) ((H.eq_fst t hw).trans (GenLoop.boundary y w hw))
    · change u = X.point at hu
      subst u
      exact (H (t,w)).property

end Parametric
section CubeCalculation
open CategoryTheory.Limits
open JointGeometry.CWReplacement.Specs (asPath)
open ConfigurationSpec (level)
open ConnectiveSpec (spectrum)

variable {K : Connective} {U : Inversion K} {cl : CentralSpec.Periodic.Classes}
  {P : Period} {y : StageCube K.Y 2 2} {f : Fourth.obj K.Y ⟶ Second.obj K.Y}
  {a : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y)}

/-- At the positive stage the localized generator is represented by the
oriented Hopf square with two successive level coordinates. -/
lemma positive_cube (W : Bridge U) (can : Canonical cl) (bot : Bott (K := K) P cl y f a) :
    ∃ v : CubicalLoop 4 (level 2),
      Quotient.mk' (mapLoop (W.h.hom.level 2) y) = Quotient.mk' v ∧
      ∀ w, v w = K.a (OrthogonalSpec.circle 1 (w 3))
        (asPath (K.g (ConnectiveSpec.square (w 0) (w 1))) (w 2)) := by
  obtain ⟨v,hv,ev⟩ := K.lift
  refine ⟨v,?_,?_⟩
  · let E := (spectrum K.a K.v).obj
    let i := colimit.ι (stablePiDiagram E 2) 2
    have hi : IsIso i := ConnectiveK.stable_ι E K.pos 2 2 (by decide)
    have inj := ((ConcreteCategory.isIso_iff_bijective i).mp hi).1
    have m := bot.1 W.h W.eval
    have hy := can K.Y 2 2 y
    erw [hy] at m
    have he : i (Additive.ofMul (Quotient.mk' (mapLoop (W.h.hom.level 2) y))) = K.u :=
      (ConcreteCategory.congr_hom (ι_colimMap (stablePiNatTrans W.h.hom 2) 2)
        (Additive.ofMul (Quotient.mk' y))).symm.trans m
    obtain ⟨v',eq,r⟩ := hv
    have eq' : v = v' := eq_of_heq eq
    subst v'
    exact Additive.ofMul.injective (inj (he.trans r.symm))
  · intro w
    rw [ev,K.form]
    rfl
end CubeCalculation
section Paths
open ConfigurationSpec (level)
open ConnectiveSpec (square)
open JointGeometry.CWReplacement.Specs (asPath)
open OrthogonalSpec (circle)
open KuStableProduct (side)
open private continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable {K : Connective} {U : Inversion K} {X : B}
abbrev V₃ := level 3

def order4 (w : Cube 5) : Cube 4 := ![w 0,w 1,w 3,w 2]
lemma order_cont : Continuous order4 := by
  apply continuous_pi
  intro i
  fin_cases i <;> exact continuous_apply _

def input5 (K : Connective) (u : BasedMap X ConnectiveSpec.D)
    (v : CubicalLoop 4 (level 2)) (z : Box5 X) : V₃ :=
  K.m.pair 1 2 (asPath (u z.2) (z.1 4)) (v (order4 z.1))

lemma first_deform [CompactSpace X] [T2Space X] (K : Connective)
    (u : BasedMap X ConnectiveSpec.D) (v w : CubicalLoop 4 (level 2)) (h : GenLoop.Homotopic v w) :
    Deform X V₃ (input5 K u v) (input5 K u w) := by
  obtain ⟨H⟩ := h
  let F : C(I × Box5 X,level 1 × level 2) :=
    ⟨fun z => (asPath (u z.2.2) (z.2.1 4),H (z.1,order4 z.2.1)),
      ((PeriodicK.evalCont _).comp ((u.hom.continuous.comp continuous_snd.snd).prodMk
        ((continuous_apply (4 : Fin 5)).comp continuous_snd.fst))).prodMk
          (H.continuous.comp (continuous_fst.prodMk (order_cont.comp continuous_snd.fst)))⟩
  refine deform_of (p := input5 K u v) (q := input5 K u w)
    (fun z => K.m.pair 1 2 (F z).1 (F z).2)
    ((K.m.cont 1 2).comp (continuous_to_kification (K := CompHaus.of (I × Box5 X)) F))
    (fun z => congrArg (K.m.pair 1 2 _) (H.apply_zero _))
    (fun z => congrArg (K.m.pair 1 2 _) (H.apply_one _)) ?_
  intro t z hz
  change K.m.pair 1 2 (asPath (u z.2) (z.1 4)) (H (t,order4 z.1)) = _
  by_cases bd : face (order4 z.1)
  · erw [H.eq_fst t bd,GenLoop.boundary v _ bd]
    exact K.m.right _ _ _
  have pt : asPath (u z.2) (z.1 4) = (level 1).point := by
    rcases hz with ⟨i,hi⟩|hx
    · fin_cases i
      · exact (bd ⟨0,hi⟩).elim
      · exact (bd ⟨1,hi⟩).elim
      · exact (bd ⟨3,hi⟩).elim
      · exact (bd ⟨2,hi⟩).elim
      · change z.1 4 = 0 ∨ z.1 4 = 1 at hi
        rcases hi with e|e <;> rw [e]
        · exact (asPath (u z.2)).source
        · exact (asPath (u z.2)).target
    · rw [hx,u.point_eq]; rfl
  rw [pt]
  exact K.m.left _ _ _

def output5 (K : Connective) (l : BasedMap (PeriodicSpec.twice X) ConnectiveSpec.D)
    (z : Box5 X) : V₃ :=
  K.a (circle 2 (z.1 4)) (K.a (circle 1 (z.1 0))
    (asPath (l (suspMk _ (z.1 2) (suspMk X (z.1 3) z.2))) (z.1 1)))

lemma side_pair (K : Connective) (t : I) (u v : level 1) :
    K.a (side t) (K.m.pair 1 1 u v) =
      K.m.pair 1 2 u (K.a (circle 1 t) v) := by
  exact (K.m.nat (OrthogonalSpec.unit 1) (circle 1 t) u v).symm.trans
    (congrArg (fun x => K.m.pair 1 2 x _) (K.v.identity _ _))

lemma middle (K : Connective) (s t : I) (v : level 1) :
    K.a (side t) (K.a (circle 1 s) v) = K.a (circle 2 s) (K.a (circle 1 t) v) :=
  (K.v.composition (side t) (circle 1 s) v).symm.trans
    ((congrArg (fun j => K.a j v) (KuStableProduct.interchange s t)).trans
      (K.v.composition _ _ _))

lemma second_deform (K : Connective) (u : BasedMap X ConnectiveSpec.D)
    (v : CubicalLoop 4 (level 2)) (ev : ∀ w, v w = K.a (circle 1 (w 3))
        (asPath (K.g (square (w 0) (w 1))) (w 2)))
    (l : BasedMap (PeriodicSpec.twice X) ConnectiveSpec.D) (m : C(X × S2,ConnectiveSpec.D))
    (hm : ∀ a b x, l (suspMk _ a (suspMk X b x)) = m (x,square a b))
    (pair : ConnectiveSpec.Pairs K.a K.v K.m.toPairing u.hom K.g m
          {z | z.1 = X.point ∨ z.2 = ∞})
    (base : ∀ z ∈ rim5 X, input5 K u v z = V₃.point) :
    Deform X V₃ (input5 K u v) (fun z => output5 K l (exchangeBox X z)) := by
  obtain ⟨p,q,hp,hq,⟨H⟩⟩ := pair
  let j : Box5 X → (X × S2) × I × I := fun z =>
    ((z.2,square (z.1 0) (z.1 1)), z.1 4,z.1 3)
  have cj : Continuous j := (continuous_snd.prodMk
    (ConnectiveK.square_continuous.comp (f := fun z : Box5 X => (z.1 0,z.1 1)) (((continuous_apply (0 : Fin 5)).comp continuous_fst).prodMk
      ((continuous_apply (1 : Fin 5)).comp continuous_fst)))).prodMk
      (((continuous_apply (4 : Fin 5)).comp continuous_fst).prodMk ((continuous_apply (3 : Fin 5)).comp continuous_fst))
  let F (z : I × Box5 X) := K.a (side (z.2.1 2)) (H (z.1,j z.2))
  have cf : Continuous F := (K.v.continuous 2 3).comp
    ((KuStableProduct.side_cont.comp ((continuous_apply (2 : Fin 5)).comp continuous_snd.fst)).prodMk
      (H.continuous.comp (continuous_fst.prodMk (cj.comp continuous_snd))))
  have start (z) : F (0,z) = input5 K u v z := by
    change K.a (side (z.1 2)) (H (0,j z)) = _
    rw [H.apply_zero]
    unfold j input5
    rw [hp,side_pair,ev]
    rfl
  refine deform_of F cf start ?_ ?_
  · intro z
    change K.a (side (z.1 2)) (H (1,j z)) = _
    rw [H.apply_one]
    unfold j
    rw [hq,middle,← hm]
    rfl
  · intro t z hz
    by_cases b : z.1 2 = 0 ∨ z.1 2 = 1
    · have e : side (z.1 2) = ∞ := by
        rcases b with e|e <;> rw [e] <;>
          norm_num [side,circle,OrthogonalSpec.unit,OrthogonalSpec.directSum]
      change K.a (side (z.1 2)) _ = _
      rw [e]
      exact K.v.infinity 2 3 _
    have bd : (z.2 = X.point ∨ square (z.1 0) (z.1 1) = ∞) ∨
        z.1 4 = 0 ∨ z.1 4 = 1 ∨ z.1 3 = 0 ∨ z.1 3 = 1 := by
      rcases hz with ⟨i,hi⟩|hx
      · fin_cases i
        · exact .inl (.inr (ConnectiveK.square_boundary _ _ (hi.imp_right Or.inl)))
        · exact .inl (.inr (ConnectiveK.square_boundary _ _ (.inr (.inr hi))))
        · exact (b hi).elim
        · exact .inr (.inr (.inr hi))
        · exact .inr (hi.imp_right Or.inl)
      exact .inl (.inl hx)
    have e : H (t,j z) = H (0,j z) := (H.eq_fst t bd).trans (H.apply_zero _).symm
    exact (congrArg (K.a (side (z.1 2))) e).trans ((start z).trans (base z hz))

abbrev outputMap (K : Connective) (h : IsCGWH X)
    (l : BasedMap (PeriodicSpec.twice X) ConnectiveSpec.D) : BasedMap (domain5 X) V₃ :=
  (right5 (D := ConnectiveSpec.spectrum K.a K.v) h l).hom.level 0

lemma output_eval (K : Connective) (h : IsCGWH X)
    (l : BasedMap (PeriodicSpec.twice X) ConnectiveSpec.D) (z : Box5 X) :
    outputMap K h l (boxPoint X z) = output5 K l z :=
  right5_eval (D := ConnectiveSpec.spectrum K.a K.v) h l _ _ _ _ _ _

lemma third_deform [CompactSpace X] [T2Space X] (K : Connective) (h : IsCGWH X)
    (l r : BasedMap (PeriodicSpec.twice X) ConnectiveSpec.D)
    (H : l.hom.HomotopicRel r.hom {(PeriodicSpec.twice X).point}) :
    Deform X V₃ (output5 K l) (output5 K r) := by
  obtain ⟨H⟩ := H
  let j : Box5 X → PeriodicSpec.twice X := fun z => suspMk _ (z.1 2) (suspMk X (z.1 3) z.2)
  have ci (i : Fin 5) : Continuous (fun z : I × Box5 X => z.2.1 i) := by fun_prop
  have cj : Continuous (fun z : I × Box5 X => j z.2) :=
    (continuous_suspMk _).comp ((ci 2).prodMk ((continuous_suspMk X).comp
      ((ci 3).prodMk continuous_snd.snd)))
  let k (t : I) : BasedMap (PeriodicSpec.twice X) ConnectiveSpec.D :=
    ⟨⟨fun x => H (t,x),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (H.eq_fst t (Set.mem_singleton _)).trans l.point_eq⟩
  let F (z : I × Box5 X) := output5 K (k z.1) z.2
  have cf : Continuous F := (K.v.continuous 2 3).comp
    (((OrthogonalSpec.continuous_circle 2).comp (ci 4)).prodMk
      ((K.v.continuous 1 2).comp (((OrthogonalSpec.continuous_circle 1).comp (ci 0)).prodMk
        ((PeriodicK.evalCont _).comp ((H.continuous.comp (continuous_fst.prodMk cj)).prodMk (ci 1))))))
  refine deform_of F cf ?_ ?_ ?_
  · have eq : k 0 = l := BasedMap.ext fun _ => H.apply_zero _
    intro z; change output5 K (k 0) z = _; rw [eq]
  · have eq : k 1 = r := BasedMap.ext fun _ => H.apply_one _
    intro z; change output5 K (k 1) z = _; rw [eq]
  intro t z hz
  exact (output_eval K h (k t) z).symm.trans ((congrArg (outputMap K h (k t))
    ((model5 X).base z hz)).trans (outputMap K h (k t)).point_eq)

lemma right_eval (W : Bridge U) (h : IsCGWH X)
    (v : BasedMap (PeriodicSpec.twice X) (zeroModel K.Y)) (z : Box5 X) :
    W.h.hom.level 3 ((right5 h v).hom.level 0 (boxPoint X z)) =
      output5 K ((onZero W.h).comp v) z := by
  unfold boxPoint
  rw [right5_eval,W.h.hom.commute,W.h.hom.commute]
  rfl

lemma left_eval (W : Bridge U) (h : IsCGWH X)
    {cl : CentralSpec.Periodic.Classes} {P : Period} {y : StageCube K.Y 2 2}
    {f : Fourth.obj K.Y ⟶ Second.obj K.Y} {a : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y)}
    (bot : Bott (K := K) P cl y f a) (laur : Laurent U cl 1)
    (u : BasedMap X (zeroModel K.Y)) (z : Box5 X) :
    W.h.hom.level 3 ((left5 h ((reverseLevels K.Y).hom ≫ f) u).hom.level 0 (boxPoint X z)) =
      input5 K ((onZero W.h).comp u) (mapLoop (W.h.hom.level 2) y) z := by
  obtain ⟨p,hp,e⟩ := bot.2.2
  let x := asPath (u z.2) (z.1 4)
  let t := order4 z.1
  unfold boxPoint
  rw [left5_eval]
  change W.h.hom.level 3 (f.hom.level 1 (suspend4 _ t x)) =
    K.m.pair 1 2 (W.h.hom.level 1 x) (W.h.hom.level 2 (y t))
  rw [e]
  obtain ⟨q,m,n,s,hm,hn⟩ := BottDiagonalCocone.together (K.e 1) (K.e 2) x (y t)
  rw [← hm,← hn,hp,W.eval,W.eval,W.eval]
  exact laur.1.2.2.1.2.1 _ _ _ _ _ _

end Paths

section Display
variable {K : Connective} {U : Inversion K} {X : B}
open ConnectiveSpec (square)
open ConfigurationSpec (level)
open JointGeometry.CWReplacement.Specs (asPath)

lemma raise_pull [CompactSpace X] [T2Space X] [CompactSpace (PeriodicSpec.twice X)]
    [T2Space (PeriodicSpec.twice X)] (c : C(X × S2,PeriodicSpec.twice X))
    (hc : ∀ x s u, c (x,square s u) = suspMk _ s (suspMk X u x)) (h : Nice X) :
    Function.Injective (fun a : G 2 X => pb c a.val) ∧
      ∀ x, pb c (raise X h 0 x).val = times (X × S2) (pb (ContinuousMap.fst : C(X × S2,X)) x.val) (pb ContinuousMap.snd beta) := by
  have eq : (dbl X).hom.comp c = collapse (wedge X.point).sub (wedge X.point).closed := by
    apply ContinuousMap.ext
    rintro ⟨x,y⟩
    obtain ⟨v,rfl⟩ := sphereTwo_surj y
    change dbl X (c (x,square (v 0) (v 1))) = _
    rw [hc,dbl_eq]
    rfl
  let : CompactSpace (suspended 2 X) := inferInstanceAs (CompactSpace (PeriodicSpec.twice X))
  let : T2Space (suspended 2 X) := inferInstanceAs (T2Space (PeriodicSpec.twice X))
  have val (x) : pb c (raise X h 0 x).val = forgetR (wedge X.point) (toSmash X x) := by
    erw [first,up0_val,pb_comp,eq]
    rfl
  refine ⟨?_,fun x => (val x).trans (smash_val X x)⟩
  intro a b
  obtain ⟨u,rfl⟩ := (raise X h 0).surjective a
  obtain ⟨v,rfl⟩ := (raise X h 0).surjective b
  intro e
  exact congrArg (raise X h 0) ((toSmash X).injective
    (smash_inj X ((val u).symm.trans (e.trans (val v)))))


/-- Descend the product representative across the two axes. The
injectivity of reduced Bott pullback determines its bundle class. -/
lemma product_display (W : Bridge U) (hx : FiniteBased X)
    (x : G 0 X) (u : BasedMap X (zeroModel K.Y)) (hu : Displays W x u) :
    ∃ (v : BasedMap (PeriodicSpec.twice X) (zeroModel K.Y))
      (l : BasedMap (PeriodicSpec.twice X) ConnectiveSpec.D),
      Displays W (raise X (niceF hx) 0 x) v ∧
      ((onZero W.h).comp v).hom.HomotopicRel l.hom {(PeriodicSpec.twice X).point} ∧
      ∃ m : C(X × S2,ConnectiveSpec.D),
        (∀ z : X × S2, z.1 = X.point ∨ z.2 = ∞ → m z = ConnectiveSpec.D.point) ∧
        (∀ a b z, l (suspMk _ a (suspMk X b z)) = m (z,square a b)) ∧
        ConnectiveSpec.Pairs K.a K.v K.m.toPairing ((onZero W.h).comp u).hom K.g m
          {z | z.1 = X.point ∨ z.2 = ∞} := by
  let := hx.1
  let := (niceF hx).2
  have hy : FiniteBased (PeriodicSpec.twice X) := fs (fs hx)
  let := hy.1
  let := (niceF hy).2
  have ox := PeriodicK.vertex hx
  have oy := PeriodicK.vertex hy
  have os := ConnectiveK.sphereTwo_vertex
  have cx := ConnectiveK.vertex_finite ox
  have cy := ConnectiveK.vertex_finite oy
  have cs := ConnectiveK.vertex_finite os
  have cp := KuTensor.finite_prod cx cs
  obtain ⟨t,ht,ext⟩ := K.tensor
  have et := tensor_unique ht
  subst t
  obtain ⟨m,hm,base,pair⟩ := (ext X S2 cx cs _ _ (pb_of _) (pb_of _)
    x.val beta ((onZero W.h).comp u).hom K.g hu K.beta).2 X.point ∞ ox os
      ((onZero W.h).comp u).point_eq K.based
  obtain ⟨c,mc,hc⟩ := PeriodicK.chartTwo X
  obtain ⟨k,hk,ek⟩ := mc.lift m ConnectiveSpec.D.point base
  let l : BasedMap (PeriodicSpec.twice X) ConnectiveSpec.D := ⟨k,ek⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,cl⟩ := K.comparison
  obtain ⟨_,onto,_,_,_,_,pull,red⟩ := (cl _ cy).2.2
  obtain ⟨a,ha⟩ := onto k
  let y : G 2 X := ⟨a,(red _ oy).2.1 _ _ ha ek⟩
  have hv := pull _ cp c _ (pb_of _) a k ha
  rw [show k.comp c = m from ContinuousMap.ext hk] at hv
  have e := ((cl _ cp).2.2.2.2.1 _ _ _ _ hv hm).mpr (ContinuousMap.Homotopic.refl _)
  obtain ⟨inj,formula⟩ := raise_pull c hc (niceF hx)
  have ey : y = raise X (niceF hx) 0 x := inj (e.trans (formula x).symm)
  obtain ⟨v,hv⟩ := PeriodicK.display W _ hy (raise X (niceF hx) 0 x)
  have hval : (raise X (niceF hx) 0 x).val = a := congrArg Subtype.val ey.symm
  refine ⟨v,l,hv,((red _ oy).2.2 _ _ _ _ hv ha ((onZero W.h).comp v).point_eq ek).mp hval,
    m,base,?_,pair⟩
  intro a b z
  exact (congrArg k (hc z a b).symm).trans (hk _)
end Display

/-- A calculation in the third space of the connective model, independent
of the localized stable category, suffices for the graded theorem. -/
def FiveLaw : Prop :=
  ∀ (K : Connective) (U : Inversion K) (cl : CentralSpec.Periodic.Classes) (P : Period)
    (y : StageCube K.Y 2 2) (f : Fourth.obj K.Y ⟶ Second.obj K.Y)
    (a : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y))
    (W : Bridge U),
    Canonical cl → Bott (K := K) P cl y f a → U.f = K.b → Laurent U cl 1 →
    ∀ (X : B) (hx : FiniteBased X) (h : IsCGWH X) (x : G 0 X),
      ∃ (u : BasedMap X (zeroModel K.Y)) (v : BasedMap (PeriodicSpec.twice X) (zeroModel K.Y)),
        Displays W x u ∧ Displays W (raise X (niceF hx) 0 x) v ∧
        ((left5 h ((reverseLevels K.Y).hom ≫ f) u).hom.level 0).hom.HomotopicRel
          ((right5 h v).hom.level 0).hom {(domain5 X).point}

lemma strict_of_five (calc₅ : FiveLaw) : StrictCalculation := by
  intro p add K U cl P y f a g W z can bot sgn laur hz _ sq X hx h x
  obtain ⟨u,v,hu,hv,hom⟩ := calc₅ K U cl P y f a W can bot sgn laur X hx h x
  let f' := (reverseLevels K.Y).hom ≫ f
  let g' := (reverseLevels U.Z).hom ≫ g
  have sq' : f' ≫ Second.map U.j = Fourth.map U.j ≫ g' := by
    unfold f' g'
    rw [Category.assoc,sq,← Category.assoc,← Category.assoc]
    exact congrArg (· ≫ g) (reverse_nat U.j)
  have eq := congrArg (· ≫ L.map (T.map (Second.map U.j))) (on_free (left5 h f' u) (right5 h v) hom)
  rw [← L.map_comp,← L.map_comp,left_move h U.j f' g' sq',right_move] at eq
  have e := positive_extension W hx h _ (hz X hx h) x u hu
  have d := positive_extension W (fs (fs hx)) (sc2 h) _ (hz _ (fs (fs hx)) (sc2 h)) _ v hv
  exact strict_test P h (z.r X hx h x)
    (z.r _ (fs (fs hx)) (sc2 h) (raise X (niceF hx) 0 x)) g'
    (level_test h _ _ g' (a1 U.Z h (PeriodicSpec.image U u))
      (a1 U.Z (sc2 h) (PeriodicSpec.image U v)) e d eq)

lemma assembleComparison (full : Prop) (calc₀ : full → StrictCalculation) :
    ComparedWith full times chart maps sigmaKU := by
  obtain ⟨a,ha⟩ := multiplication
  have hm := fun P Q q u i j v w l x y => (ha P Q q u i j v w l x y).2
  obtain ⟨p,add⟩ := Triangles.additive.{0}
  let := p
  let : stableShiftEquivalence.{0}.functor.Additive := add _
  obtain ⟨K,cl,P,y,f,g,U,_,F,_,w,_,can,bot,sgn,laur,_,comp,_⟩ := CentralLocalization.result.2
  obtain ⟨W⟩ := PeriodicK.bridge laur.2.1
  obtain ⟨t,ht,ext⟩ := K.tensor
  have et := tensor_unique ht
  subst t
  -- Use the preadditive structure supplied along with additivity of the shift.
  have hc := comp
  obtain ⟨G,b₀,b,v,mul,sq,susp,beq,_,act,_⟩ := hc
  obtain ⟨z,hz⟩ := PeriodicK.zeroSlice Triangles.adjunction Triangles.freeCofiber W
  let E := iso P b z
  refine ⟨nicePair,compareK,pullback,multiply,a,internal,concreteLaws,graded,pairMaps,
    coefficients,hm,internal_stage,paired,p,K,U,cl,P,y,f,g,F,w,W,b,v,E,stages E,can,bot,sgn,
    laur,comp,act,ext,PeriodicK.tensor W laur ext,normalize P W b z hz,?_,
    ?_,reps W _ ?_,fun _ _ _ _ _ _ _ _ _ _ => rfl,ops E (fun q {_ _} => iso_nat P b z q) a hm,?_,PeriodicK.pairs⟩
  · obtain ⟨D,v₀,hv⟩ := normalize P W b z hz
    exact ⟨D,v₀,hv,boundary hv (fun q {_ _} => iso_nat P b z q)⟩
  · intro hfull
    have strict := calc₀ hfull K U cl P y f g G W z can bot sgn laur hz mul sq
    have hb : Suspended P G b.hom := by
      rw [beq,one_zsmul]
      exact susp
    exact spectral_of_square P W b z hz y ⟨G,hb,mul⟩ (square_of_strict P b z G hb strict)
  · intro X hx h
    unfold E
    rw [initial P b z 0 0 0 rfl (.inl rfl),atOrigin]
    exact hz X hx h
  · intro X hx
    exact ⟨(Triangles.adjunction X hx.2.some).choose,fs hx⟩

theorem comparison : result := by
  refine ⟨times,raise,chart,maps,sigmaKU,tensorRing,extension,pairs,spheres,realized,
    ⟨nicePair,compareK,pullback,multiply,internal,concreteLaws,graded,multiplication,
      pairMaps,coefficients,internal_stage⟩,periodicity,assembleComparison False False.elim⟩

theorem fullComparison_of_strict (calc₀ : StrictCalculation) : fullResult := by
  refine ⟨times,raise,chart,maps,sigmaKU,tensorRing,extension,pairs,spheres,realized,
    ⟨nicePair,compareK,pullback,multiply,internal,concreteLaws,graded,multiplication,
      pairMaps,coefficients,internal_stage⟩,periodicity,assembleComparison True (fun _ => calc₀)⟩
theorem fullComparison_of_five (calc₅ : FiveLaw) : fullResult :=
  fullComparison_of_strict (strict_of_five calc₅)

lemma Deform.target_base {X Y : B} {p q : Box5 X → Y}
    (d : Deform X Y p q) : ∀ z ∈ rim5 X, q z = Y.point := by
  obtain ⟨a,b,_,rfl,h,⟨H⟩⟩ := d
  intro z hz
  exact (H.apply_one z).symm.trans ((H.eq_fst 1 hz).trans (h z hz))

/-- At level three the input coordinates are (a,b,d,c) for the Hopf
cube and e for the original loop. The tensor homotopy followed by
interchange gives structure coordinates e,c and loop coordinate d over
the square (a,b). Exchanging (a,b) with (c,d) gives the output. -/
lemma fiveLaw : FiveLaw := by
  intro K U cl P y f a W can bot _ laur X hx h x
  let := hx.1
  let := (niceF hx).2
  obtain ⟨u,hu⟩ := PeriodicK.display W X hx x
  obtain ⟨v,l,hv,hl,m,_,hm,pair⟩ := product_display W hx x u hu
  obtain ⟨w,hw,ew⟩ := positive_cube W can bot
  let u' := (onZero W.h).comp u
  let v' := (onZero W.h).comp v
  have d₁ := first_deform K u' _ w (Quotient.exact hw)
  have d₂ := second_deform K u' w ew l m hm pair d₁.target_base
  have d₃ := exchange_even (outputMap K h l)
  have e : (fun z => outputMap K h l (boxPoint X z)) = output5 K l :=
    funext (output_eval K h l)
  have e' : (fun z => outputMap K h l (boxPoint X (exchangeBox X z))) =
      fun z => output5 K l (exchangeBox X z) := funext fun z => output_eval K h l _
  rw [e',e] at d₃
  have d₄ := third_deform K h l v' hl.symm
  have d := ((d₁.trans d₂).trans d₃).trans d₄
  let A : BasedMap (domain5 X) (K.Y.obj.stage 3) :=
    (left5 h ((reverseLevels K.Y).hom ≫ f) u).hom.level 0
  let B₀ : BasedMap (domain5 X) (K.Y.obj.stage 3) := (right5 h v).hom.level 0
  let k := W.h.hom.level 3
  have ha : (fun z => k (A (boxPoint X z))) =
      input5 K u' (mapLoop (W.h.hom.level 2) y) := funext (left_eval W h bot laur u)
  have hb : (fun z => k (B₀ (boxPoint X z))) = output5 K v' := funext (right_eval W h v)
  rw [← ha,← hb] at d
  have hom := descend5 (k.comp A) (k.comp B₀) d
  have cells : FiniteBased (domain5 X) := fs (fs (fs (fs (fs hx))))
  have inj := (PeriodicK.weakPost cells.2.some k (PeriodicK.evaluationWeak W 3)).1
  have c : cls A = cls B₀ := inj (Quotient.sound hom)
  exact ⟨u,v,hu,hv,Quotient.exact c⟩

theorem fullComparison : fullResult := fullComparison_of_five fiveLaw

end GradedComparison
end IndexGeometry.TOP05.PeriodicTheory

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_8
noncomputable section
namespace Top04.Bockstein
universe u
variable {G : ℤ → Type u} [∀ n, AddCommGroup (G n)]

lemma incoming_add (d : Diff G) (n : ℤ) : incoming d (n+1) = (d n).range := by
  suffices ∀ m, m = n → ∀ h : m + 1 = n + 1, (h ▸ (d m).range : AddSubgroup (G (n+1))) = (d n).range from
    this _ (add_sub_cancel_right n 1) _
  rintro _ rfl _
  rfl

lemma zeroClass (d : Diff G) (n : ℤ) (x : G (n+1)) (h : d (n+1) x = 0) :
    cl d (n+1) x h = 0 ↔ ∃ y, d n y = x := by
  refine (QuotientAddGroup.eq_zero_iff (⟨x,h⟩ : (d (n+1)).ker)).trans ?_
  change x ∈ incoming d (n+1) ↔ _
  rw [incoming_add]
  rfl

lemma everyDegree (P : ℤ → Prop) (h : ∀ n, P (n+1)) (n : ℤ) : P n :=
  Int.sub_add_cancel n 1 ▸ h (n-1)

lemma reps (d : Diff G) (n : ℤ) (a : H d n) : ∃ x h, cl d n x h = a := by
  obtain ⟨⟨x,h⟩,rfl⟩ := QuotientAddGroup.mk'_surjective
    ((incoming d n).comap (d n).ker.subtype) a
  exact ⟨x,h,rfl⟩

lemma clSub (d : Diff G) (n : ℤ) (x y : G n) (hx : d n x = 0) (hy : d n y = 0) :
    cl d n (x-y) (by rw [map_sub,hx,hy,sub_zero]) = cl d n x hx - cl d n y hy :=
  map_sub (proj d n) ⟨x,hx⟩ ⟨y,hy⟩

lemma descend {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {I : Type u} (a : I → A) (b : I → B) (sur : Function.Surjective a)
    (diff : ∀ x y, ∃ z, a z = a x - a y ∧ b z = b x - b y)
    (ker : ∀ x, a x = 0 → b x = 0) :
    ∃ f : A →+ B, ∀ x, f (a x) = b x := by
  choose r hr using sur
  let f := fun x => b (r x)
  have hf (x) : f (a x) = b x := by
    obtain ⟨z,h,k⟩ := diff (r (a x)) x
    exact sub_eq_zero.mp (k.symm.trans (ker z (by rw [h,hr,sub_self])))
  have hs (x y) : f (x-y) = f x - f y := by
    obtain ⟨z,h,k⟩ := diff (r x) (r y)
    rw [hr,hr] at h
    rw [← h,hf]
    exact k
  exact ⟨AddMonoidHom.mk' f (fun x y => sub_eq_iff_eq_add.mp
    ((hs (x+y) y).symm.trans (congrArg f (add_sub_cancel_right x y)))),hf⟩

lemma factor {A B I : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup I]
    (a : I →+ A) (b : I →+ B) (sur : Function.Surjective a)
    (ker : ∀ x, a x = 0 → b x = 0) :
    ∃ f : A →+ B, ∀ x, f (a x) = b x :=
  descend a b sur (fun x y => ⟨x-y,map_sub a x y,map_sub b x y⟩) ker

namespace Couple
variable {D E : ℤ → Type u} [∀ n, AddCommGroup (D n)] [∀ n, AddCommGroup (E n)]
  (c : Couple D E)

lemma kj (n) (x) : c.k n (c.j n x) = 0 := (c.jk n _).mpr ⟨x,rfl⟩

lemma dj (n) (x) : c.d n (c.j n x) = 0 := by
  change c.j _ (c.k _ _) = 0
  rw [c.kj,map_zero]

lemma jNext (n : ℤ) :
    ∃ j : (c.i n).range →+ H c.d n, ∀ x,
      j ((c.i n).rangeRestrict x) = cl c.d n (c.j n x) (c.dj n x) := by
  induction n using everyDegree
  rename_i n
  let b := (proj c.d (n+1)).comp ((c.j (n+1)).codRestrict (c.d (n+1)).ker (c.dj (n+1)))
  apply factor _ b (c.i (n+1)).rangeRestrict_surjective
  intro x hx
  change cl c.d (n+1) (c.j _ x) _ = 0
  apply (zeroClass ..).mpr
  obtain ⟨y,hy⟩ := (c.ki n x).mp (congrArg Subtype.val hx)
  exact ⟨y,congrArg (c.j _) hy⟩

lemma kNext (n : ℤ) :
    ∃ k : H c.d n →+ (c.i (n+1)).range, ∀ x h,
      (k (cl c.d n x h)).val = c.k n x := by
  induction n using everyDegree
  rename_i n
  let b := ((c.k (n+1)).comp (c.d (n+1)).ker.subtype).codRestrict (c.i ((n+1)+1)).range
    (fun x => (c.ij _ _).mp x.property)
  suffices ∃ k : H c.d (n+1) →+ (c.i ((n+1)+1)).range, ∀ x, k (proj c.d (n+1) x) = b x by
    obtain ⟨k,hk⟩ := this
    exact ⟨k,fun x h => congrArg Subtype.val (hk ⟨x,h⟩)⟩
  apply factor _ _ (QuotientAddGroup.mk'_surjective _)
  rintro ⟨x,h⟩ hx
  apply Subtype.ext
  change c.k (n+1) x = 0
  obtain ⟨y,rfl⟩ := (zeroClass c.d n x h).mp hx
  exact c.kj _ _

lemma derived : Derived c := by
  choose j hj using c.jNext
  choose k hk using c.kNext
  let i := fun n => (c.i n).rangeRestrict.comp (c.i n).range.subtype
  have hi (n) (x : (c.i n).range) : i n x = (c.i n).rangeRestrict x.val := rfl
  refine ⟨fun n x => c.dj _ _, ⟨i,j,k,?_,?_,?_⟩,fun _ _ => rfl,
    fun n x => ⟨_,hj n x⟩,hk⟩
  · intro n
    induction n using everyDegree
    rename_i n
    intro z
    obtain ⟨x,rfl⟩ := (c.i (n+1)).rangeRestrict_surjective z
    rw [hj,zeroClass]
    constructor
    · rintro ⟨e,he⟩
      have hz : c.j (n+1) (x - c.k n e) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr he.symm
      obtain ⟨y,hy⟩ := (c.ij _ _).mp hz
      refine ⟨(c.i _).rangeRestrict y, Subtype.ext ?_⟩
      change c.i _ (c.i _ y) = c.i _ x
      rw [hy,map_sub,(c.ki n _).mpr ⟨e,rfl⟩,sub_zero]
    · rintro ⟨y,hy⟩
      have hz : c.i (n+1) (x - y.val) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hy.symm)
      obtain ⟨e,he⟩ := (c.ki n _).mp hz
      refine ⟨e,?_⟩
      change c.j _ (c.k _ _) = _
      rw [he,map_sub,(c.ij _ _).mpr y.property,sub_zero]
  · intro n a
    obtain ⟨x,h,rfl⟩ := reps c.d n a
    constructor
    · intro ha
      obtain ⟨y,rfl⟩ := (c.jk n x).mp ((hk n x h).symm.trans (congrArg Subtype.val ha))
      exact ⟨_,hj n y⟩
    · rintro ⟨z,hz⟩
      obtain ⟨y,rfl⟩ := (c.i n).rangeRestrict_surjective z
      rw [← hz,hj]
      exact Subtype.ext ((hk _ _ _).trans (c.kj n y))
  · intro n z
    constructor
    · intro hz
      obtain ⟨x,hx⟩ := (c.ki n z.val).mp (congrArg Subtype.val hz)
      have h : c.d n x = 0 := (c.ij _ _).mpr (hx.symm ▸ z.property : c.k n x ∈ (c.i _).range)
      exact ⟨cl c.d n x h,Subtype.ext ((hk _ _ _).trans hx)⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨x,h,rfl⟩ := reps c.d n a
      apply Subtype.ext
      rw [hi]
      change c.i _ (k _ _).val = 0
      rw [hk]
      exact (c.ki n _).mpr ⟨x,rfl⟩
end Couple

theorem derivation : Derivation.{u} := fun _ _ _ _ c => c.derived

variable (p : ℕ) (d : Diff G)
lemma redZero {A : Type u} [AddCommGroup A] (x : A) :
    red p x = 0 ↔ ∃ y, p • y = x :=
  QuotientAddGroup.eq_zero_iff x (N := (mult p A).range)

lemma redSur {A : Type u} [AddCommGroup A] : Function.Surjective (red p (A := A)) :=
  QuotientAddGroup.mk'_surjective _

lemma barRed (n) (x : G n) : bar p d n (red p x) = red p (d n x) := rfl

lemma reducedCycle (n) (x : G n) (h : d n x = 0) : bar p d n (red p x) = 0 := by
  rw [barRed,h,map_zero]

lemma divisibleCycle (n) (x : G n) (y) (h : d n x = p • y) : bar p d n (red p x) = 0 :=
  (redZero p _).mpr ⟨y,h.symm⟩

lemma reductionMap (n : ℤ) :
    ∃ j : H d n →+ H (bar p d) n, ∀ x h,
      j (cl d n x h) = cl (bar p d) n (red p x) (reducedCycle p d n x h) := by
  induction n using everyDegree
  rename_i m
  let b := (proj (bar p d) (m+1)).comp
    (((red p).comp (d (m+1)).ker.subtype).codRestrict (bar p d (m+1)).ker
      (fun x => reducedCycle p d _ _ x.property))
  suffices ∃ j : H d (m+1) →+ H (bar p d) (m+1), ∀ x, j (proj d (m+1) x) = b x by
    obtain ⟨j,hj⟩ := this
    exact ⟨j,fun x h => hj ⟨x,h⟩⟩
  apply factor _ _ (QuotientAddGroup.mk'_surjective _)
  rintro ⟨x,h⟩ hx
  obtain ⟨y,rfl⟩ := (zeroClass d m x h).mp hx
  exact (zeroClass (bar p d) m _ (reducedCycle p d _ _ h)).mpr ⟨red p y,rfl⟩

variable [∀ n, IsAddTorsionFree (G n)]
variable {p d} (hp : p.Prime) (hd : Square d)
include hp in
lemma cancelP {A : Type u} [AddCommGroup A] [IsAddTorsionFree A] {x y : A}
    (h : p • x = p • y) : x = y :=
  eq_of_nsmul_eq_nsmul_of_addCommute hp.ne_zero (AddCommute.all _ _) h

include hp hd in
lemma divided {n} {x : G n} {y} (h : d n x = p • y) : d (n+1) y = 0 := by
  apply cancelP hp
  rw [← map_nsmul,← h,hd n x,nsmul_zero]

omit [∀ n, IsAddTorsionFree (G n)] in
lemma boundaryLift (n) (x : G (n+1)) (h : bar p d (n+1) (red p x) = 0)
    (hz : cl (bar p d) (n+1) (red p x) h = 0) :
    ∃ z t, x - d n z = p • t := by
  obtain ⟨a,ha⟩ := (zeroClass _ _ _ h).mp hz
  obtain ⟨z,rfl⟩ := redSur p a
  rw [barRed] at ha
  have h0 : red p (x - d n z) = 0 := by rw [map_sub,ha,sub_self]
  obtain ⟨t,ht⟩ := (redZero _ _).mp h0
  exact ⟨z,t,ht.symm⟩

omit [∀ n, IsAddTorsionFree (G n)] in
lemma liftReps (p : ℕ) (d : Diff G) (n) (a : H (bar p d) n) :
    ∃ x y, ∃ (h : d n x = p • y), cl (bar p d) n (red p x) (divisibleCycle p d n x y h) = a := by
  obtain ⟨b,hb,rfl⟩ := reps _ _ a
  obtain ⟨x,rfl⟩ := redSur p b
  obtain ⟨y,hy⟩ := (redZero p (d n x)).mp hb
  exact ⟨x,y,hy.symm,rfl⟩

include hp hd in
lemma connecting (n : ℤ) :
    ∃ k : H (bar p d) n →+ H d (n+1), ∀ x y (h : d n x = p • y),
      k (cl (bar p d) n (red p x) (divisibleCycle p d n x y h)) =
        cl d (n+1) y (divided hp hd h) := by
  induction n using everyDegree
  rename_i m
  let I := {a : G (m+1) × G (m+1+1) // d (m+1) a.1 = p • a.2}
  let a := fun z : I => cl (bar p d) (m+1) (red p z.val.1)
    (divisibleCycle p d _ _ _ z.property)
  let b := fun z : I => cl d (m+1+1) z.val.2 (divided hp hd z.property)
  suffices ∃ k : H (bar p d) (m+1) →+ H d (m+1+1), ∀ z, k (a z) = b z by
    obtain ⟨k,hk⟩ := this
    exact ⟨k,fun x y h => hk ⟨(x,y),h⟩⟩
  apply descend
  · intro e
    obtain ⟨x,y,h,rfl⟩ := liftReps p d _ e
    exact ⟨⟨(x,y),h⟩,rfl⟩
  · rintro ⟨⟨x,y⟩,h⟩ ⟨⟨w,v⟩,g⟩
    change d _ x = p • y at h
    change d _ w = p • v at g
    have l : d (m+1) (x-w) = p • (y-v) := by rw [map_sub,h,g,nsmul_sub]
    refine ⟨⟨(x-w,y-v),l⟩,?_,clSub d _ y v _ _⟩
    dsimp only [a]
    rw [← clSub]
    exact congrArg (proj _ _) (Subtype.ext (map_sub (red p) x w))
  · rintro ⟨⟨x,y⟩,h⟩ hz
    change d _ x = p • y at h
    obtain ⟨z,t,ht⟩ := boundaryLift m x (divisibleCycle p d _ _ _ h) hz
    apply (zeroClass d (m+1) y (divided hp hd h)).mpr
    refine ⟨t,cancelP hp ?_⟩
    rw [← map_nsmul,← ht,map_sub,hd m z,sub_zero,h]

omit [∀ n, IsAddTorsionFree (G n)] in
lemma clMul (p : ℕ) (d : Diff G) (n) (x : G n) (h : d n x = 0) :
    p • cl d n x h = cl d n (p • x) (by rw [map_nsmul,h,nsmul_zero]) :=
  (map_nsmul (proj d n) p (⟨x,h⟩ : (d n).ker)).symm

omit [∀ n, IsAddTorsionFree (G n)] in
lemma trivialClass (d : Diff G) (n) (x : G n) (h : d n x = 0) (hx : x = 0) :
    cl d n x h = 0 :=
  (congrArg (proj d n) (show (⟨x,h⟩ : (d n).ker) = 0 from Subtype.ext hx)).trans
    (map_zero _)

theorem first : First.{u} := by
  intro G _ _ d hd p hp
  choose j hj using reductionMap p d
  choose k hk using connecting hp hd
  refine ⟨?_,?_,⟨fun n => mult p (H d n),j,k,?_,?_,?_⟩,Couple.derived _,
    fun _ _ => rfl,fun n x h => ⟨_,hj n x h⟩,?_⟩
  · intro n a
    obtain ⟨x,rfl⟩ := redSur p a
    rw [barRed,barRed,hd n x,map_zero]
  · exact fun n => ⟨fun _ _ h => cancelP hp h,redSur p,redZero p,barRed p d n,
      fun x => map_nsmul (d n) p x⟩
  · intro n
    induction n using everyDegree
    rename_i m
    intro a
    constructor
    · obtain ⟨x,h,rfl⟩ := reps d _ a
      rw [hj]
      intro hz
      obtain ⟨z,t,ht⟩ := boundaryLift m x _ hz
      have ht' : d (m+1) t = 0 := by
        apply cancelP hp
        rw [← map_nsmul,← ht,map_sub,h,hd m z,sub_zero,nsmul_zero]
      refine ⟨cl d _ t ht',?_⟩
      change p • cl d _ t ht' = _
      rw [clMul]
      apply Eq.symm
      apply sub_eq_zero.mp
      rw [← clSub]
      apply (zeroClass ..).mpr
      exact ⟨z,by rw [← ht,sub_sub_cancel]⟩
    · rintro ⟨b,rfl⟩
      obtain ⟨x,h,rfl⟩ := reps d _ b
      change j _ (p • cl d _ x h) = 0
      rw [clMul,hj]
      exact trivialClass _ _ _ _ ((redZero p _).mpr ⟨x,rfl⟩)
  · intro n a
    constructor
    · obtain ⟨x,y,h,rfl⟩ := liftReps p d _ a
      rw [hk n x y h,zeroClass]
      rintro ⟨z,rfl⟩
      have ht : d n (x - p • z) = 0 := by rw [map_sub,map_nsmul,h,sub_self]
      refine ⟨cl d n _ ht,?_⟩
      rw [hj]
      apply congrArg (proj _ _)
      apply Subtype.ext
      change red p (x - p • z) = red p x
      rw [map_sub,(redZero p _).mpr ⟨z,rfl⟩,sub_zero]
    · rintro ⟨b,rfl⟩
      obtain ⟨x,h,rfl⟩ := reps d _ b
      have ht : d n x = p • (0 : G (n+1)) := by rw [h,nsmul_zero]
      rw [hj,hk n x 0 ht]
      exact trivialClass _ _ _ _ rfl
  · intro n a
    change p • a = 0 ↔ _
    constructor
    · obtain ⟨y,hy,rfl⟩ := reps d _ a
      rw [clMul,zeroClass]
      rintro ⟨x,h⟩
      exact ⟨_,hk n x y h⟩
    · rintro ⟨e,rfl⟩
      obtain ⟨x,y,h,rfl⟩ := liftReps p d _ e
      rw [hk n x y h,clMul,zeroClass]
      exact ⟨x,h⟩
  · rintro n _ hz x rfl
    obtain ⟨y,hy⟩ := (redZero p (d n x)).mp hz
    have h := divided hp hd hy.symm
    refine ⟨y,hy.symm,fun w hw => cancelP hp (hw.symm.trans hy.symm),h,
      reducedCycle p d _ _ h,hk n x y hy.symm,?_⟩
    change j _ (k _ _) = _
    rw [hk n x y hy.symm,hj]

end Top04.Bockstein

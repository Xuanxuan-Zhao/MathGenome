import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EightGrading
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Antipodal

noncomputable section
namespace IndexGeometry.TOP05.EightGrading
open RealSpec RealGluingSpec RealGluing RealGluing.Sequence BalancedSpec
open AntipodalSpec EightfoldSpec Antipodal
open scoped Quaternion OnePoint
universe u
set_option maxHeartbeats 800000
variable {P Q R : RealSpec.Pointed.{u}}

private def Link (P Q : RealSpec.Pointed.{u}) :=
  ∃ e : reduced P ≃+ reduced Q, Change e

private lemma chain (a : Link P Q) (b : Link Q R) : Link P R := by
  obtain ⟨e,h⟩ := a
  obtain ⟨f,k⟩ := b
  exact ⟨e.trans f,h.trans k⟩

private lemma coord (hp : Good P) (hq : Good Q) (i : Arrow P Q)
    (c : Coordinates i) (b : Function.Bijective i.f) : Link Q P := by
  obtain ⟨cp,tp⟩ := hp
  obtain ⟨cq,tq⟩ := hq
  let e := AddEquiv.ofBijective (Balanced.res i) (res_bijective i b)
  exact ⟨e,Change.coord i c b e (induces i).choose_spec⟩

private lemma extend_bij (i : Arrow P Q) (b : Function.Bijective i.f) :
    Function.Bijective (extend F i).f := by
  have base (x : P.base) (z : F.base) (e : i.f x = Q.base.point ∨ z = F.base.point) :
      pt P F x z = (smashSpace P F).base.point :=
    (atPt _ _ _ _).2 (e.imp_left (fun he => b.1 (he.trans i.pt.symm)))
  constructor
  · rintro ⟨x,z⟩ ⟨y,w⟩ e
    change pt Q F (i.f x) z = pt Q F (i.f y) w at e
    rcases splitPt e with ⟨a,rfl⟩|⟨a,d⟩
    · exact congrArg (fun u => pt P F u z) (b.1 a)
    · exact (base _ _ a).trans (base _ _ d).symm
  · rintro ⟨y,z⟩
    obtain ⟨x,rfl⟩ := b.2 y
    exact ⟨pt P F x z,rfl⟩

private lemma under (hp : Good P) (hq : Good Q) (i : Arrow P Q)
    (c : Coordinates i) (b : Function.Bijective i.f) (n : ℕ) :
    Link (neg n Q) (neg n P) := by
  induction n generalizing P Q with
  | zero => exact coord hp hq i c b
  | succ n ih => exact ih (gs hp) (gs hq) _ (.outer c) (extend_bij i b)

private lemma swap (hp : Good P) (m : ℕ) :
    Link (neg m (smash (susp P))) (neg m (susp (smash P))) := by
  let i := Antipodal.flip hp goodBalanced gf
  let j := Antipodal.flip hp gf goodBalanced
  refine under (gs (gb hp)) (gb (gs hp)) i (.swap P i (flip_val hp goodBalanced gf)) ?_ m
  constructor
  · apply Function.LeftInverse.injective (g := j.f)
    rintro ⟨⟨p,z⟩,t⟩
    exact (congrArg j.f (flip_val hp goodBalanced gf p z t)).trans
      (flip_val hp gf goodBalanced p t z)
  · apply Function.RightInverse.surjective (g := j.f)
    rintro ⟨⟨p,t⟩,z⟩
    exact (congrArg i.f (flip_val hp gf goodBalanced p t z)).trans
      (flip_val hp goodBalanced gf p z t)

private lemma movePlane (hp : Good P) (n m : ℕ) :
    Link (neg m (smash (neg n P))) (neg m (neg n (smash P))) := by
  induction n generalizing P m with
  | zero => exact ⟨_,Change.refl _⟩
  | succ n ih =>
    refine chain (ih (gs hp) m) ?_
    simpa only [neg, Function.iterate_add_apply, Function.iterate_one] using swap hp (m+n)

private lemma cancel (hp : Good P) (n : ℕ) :
    Link (neg n P) (neg n (twice P)) := by
  have h : Good (neg n P) := repGood gf n hp
  obtain ⟨i,b,v⟩ := merge P hp
  exact chain ⟨_,Change.bott _ _ (β_step h)⟩ (chain (movePlane hp n 0)
    (under (twiceGood hp) (gb hp) i (.plane P i (fun p x y => v p y x)) b n))

private lemma step (hp : Good P) (q : ℤ) (n : ℕ) :
    Link (neg n (suspended q P)) (neg (n+1) (suspended (q+1) P)) := by
  by_cases h : q < 0
  · have e : suspended q P = susp (suspended (q+1) P) := by
      unfold suspended
      rw [ite_eq_left (by omega),ite_eq_left (by omega),
        show q.natAbs = (q+1).natAbs + 1 by omega,Function.iterate_succ_apply']
    rw [e]
    exact ⟨_,Change.refl _⟩
  · have e : suspended (q+1) P = smashSpace (suspended q P) EightfoldSpec.N := by
      by_cases hz : q = 0
      · subst q
        rfl
      unfold suspended
      rw [ite_eq_right (by omega),ite_eq_right (by omega),
        show (q+1).natAbs = q.natAbs + 1 by omega,Function.iterate_succ_apply']
    rw [e]
    exact cancel (suspendedGood q hp) n

private lemma steps (hp : Good P) (q : ℤ) (n : ℕ) :
    Link (suspended q P) (neg n (suspended (q+n) P)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    exact ⟨_,Change.refl _⟩
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact chain ih (step hp _ n)

variable {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]

private def reindex (c : Chart Z P) (e : W ≃ₜ Z) : Chart W P where
  f := c.f ∘ e
  emb := c.emb.comp e.isOpenEmbedding
  onto := by rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,c.onto]

private def unpack (Z : Type u) [TopologicalSpace Z] :
    (Z × ℍ) ≃ₜ ((((Z × ℝ) × ℝ) × ℝ) × ℝ) where
  toFun p := ((((p.1,p.2.re),p.2.imI),p.2.imJ),p.2.imK)
  invFun p := (p.1.1.1.1,⟨p.1.1.1.2,p.1.1.2,p.1.2,p.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (((continuous_fst.prodMk (Quaternion.continuous_re.comp continuous_snd)).prodMk
      (Quaternion.continuous_imI.comp continuous_snd)).prodMk
      (Quaternion.continuous_imJ.comp continuous_snd)).prodMk
      (Quaternion.continuous_imK.comp continuous_snd)
  continuous_invFun := by
    refine continuous_fst.fst.fst.fst.prodMk ?_
    let f := fun p : ((((Z × ℝ) × ℝ) × ℝ) × ℝ) =>
      (WithLp.toLp 2 ![p.1.1.1.2,p.1.1.2,p.1.2,p.2] : V)
    have hf : Continuous f := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp hf

private def addFour (c : Chart Z P) : Chart (Z × ℍ) (neg 4 P) :=
  reindex ((((c.add fixedLine).add fixedLine).add fixedLine).add fixedLine) (unpack Z)

private def source (hp : Good P) : Chart (Away P × ℍ × ℍ) (neg 8 P) :=
  reindex (addFour (addFour (away P hp))) (Homeomorph.prodAssoc _ _ _).symm

private def target (hp : Good P) : Chart (Away P × ℍ × ℍ) (smashSpace P D) :=
  (away P hp).add (fixed (ℍ × ℍ))

private lemma goodD : Good D :=
  ⟨inferInstanceAs (CompactSpace S8),inferInstanceAs (T2Space S8)⟩

private lemma block_zero (P : RealSpec.Pointed.{u}) (x : ℍ) :
    block P P.base.point x = (neg 4 P).base.point := by
  unfold block
  rw [(smash_zero _ _).2 (Or.inl rfl),(smash_zero _ _).2 (Or.inl rfl),
    (smash_zero _ _).2 (Or.inl rfl),(smash_zero _ _).2 (Or.inl rfl)]
  rfl

private lemma eight (hp : Good P) : Link (neg 8 P) (smashSpace P D) := by
  have hs : Good (neg 8 P) := repGood gf 8 hp
  have ht := goodSmash hp goodD
  let s := (source hp).homeo hs
  let t := (target hp).homeo ht
  let e := s.symm.trans t
  have hit (a : Away P × ℍ × ℍ) : e ((source hp).f a) = (target hp).f a :=
    congrArg t (s.symm_apply_apply (↑a : OnePoint (Away P × ℍ × ℍ)))
  have base : e (neg 8 P).base.point = (smashSpace P D).base.point :=
    congrArg t (s.symm_apply_apply ∞)
  have act (x : (neg 8 P).base) :
      e ((neg 8 P).action.act x) = (smashSpace P D).action.act (e x) := by
    rcases chart_cases (source hp) x with rfl | ⟨⟨p,a,b⟩,rfl⟩
    · rw [(neg 8 P).fixed,base,(smashSpace P D).fixed]
    · let y : Away P := ⟨P.action.act p.val, fun h =>
        p.property (P.action.square.injective (h.trans P.fixed.symm))⟩
      rw [hit]
      exact hit (y,a,b)
  let i : Arrow (neg 8 P) (smashSpace P D) := ⟨⟨⟨e,e.continuous⟩,act⟩,base⟩
  have c : Coordinates i := by
    apply Coordinates.eight
    intro p x y
    by_cases h : p = P.base.point
    · subst p
      erw [block_zero,block_zero,i.pt,mk_base]
    · exact hit (⟨p,h⟩,x,y)
  obtain ⟨a,h⟩ := coord hs ht i c e.bijective
  exact ⟨a.symm,h.symm⟩

theorem result (P : RealSpec.Pointed.{u}) (hp : Good P) (q : ℤ) :
    ∃ a : graded (q - 8) P ≃+ reduced (smashSpace (suspended q P) D), Change a := by
  have h := steps hp (q-8) 8
  rw [show q - 8 + ((8 : ℕ) : ℤ) = q by omega] at h
  exact chain h (eight (suspendedGood q hp))

end IndexGeometry.TOP05.EightGrading

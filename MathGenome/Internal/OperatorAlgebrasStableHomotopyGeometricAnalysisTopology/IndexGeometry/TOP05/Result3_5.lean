import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottInverse

noncomputable section
namespace IndexGeometry.TOP05.BottProduct
open BottProductSpec Products BottSpec BundleGroup Gluing GluingSpec ProductOperator
open BundleKSpec (K0 ofBundle rankAt evaluation)
universe u
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem dualNumbers (t : Binary.{u}) (ht : TensorRing t) : ringFormula t := by
  intro X _ _ _ p r hp hr
  obtain ⟨i,hi,_⟩ := BottInverse.inverse t ht p r hp hr
  obtain ⟨one,mul⟩ := ht.natural _ p hp
  have sq := BottInverse.pulled_square t r ht hr
  refine ⟨i.symm,hi,?_,?_,?_⟩
  · simp [hi,one]
  · simp [hi,one,ht.unit]
  intro a b c d
  have middle : t _ (t _ (p b) (r beta)) (p c) = t _ (p (t X b c)) (r beta) := by
    rw [mul,ht.assoc,ht.assoc,ht.comm (r beta) (p c)]
  have last : t _ (t _ (p b) (r beta)) (t _ (p d) (r beta)) = 0 := by
    rw [ht.assoc, ht.comm (r beta) (t _ (p d) (r beta)),ht.assoc,sq,map_zero,map_zero]
  simp only [hi,map_add,AddMonoidHom.add_apply,last,middle,mul]
  rw [ht.assoc (p a) (p d) (r beta)]
  abel

variable {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

lemma constantBundle (x : X) (E : PlaneBundle ℂ X) (n : ℕ)
    (e : Vec n ≃ₗ[ℂ] E.Fiber x) :
    pb (ContinuousMap.const Y x) (ofBundle E) = ofBundle (.trivial ℂ Y n) := by
  rw [pb_of]
  symm
  apply value_of_continuous (fun _ => e)
  intro T _ b hb v hv
  exact (pulled E (ContinuousMap.const Y x) b hb _).mpr ((fixedGood E x _).mpr
    (e.toContinuousLinearEquiv.continuous.comp ((trivialGood n b hb v).mp hv)))

lemma constantZero (x : X) (a : K0 X) (ha : evaluation ℂ x a = 0) :
    pb (ContinuousMap.const Y x) a = 0 := by
  obtain ⟨E,n,rfl⟩ := normal a
  rw [BundleK.evaluation_zero_iff,map_sub,rankBundle,rankBundle] at ha
  have h : E.rank x = n := Nat.cast_injective (R := ℤ) (sub_eq_zero.mp ha)
  subst n
  rw [map_sub,constantBundle x E _ (frame E x).toLinearEquiv,pb_of,
    isoK (pullTrivial _ _),sub_self]

lemma zeroConstant (x : X) (a : K0 X) (ha : pb (ContinuousMap.const X x) a = 0) :
    evaluation ℂ x a = 0 := by
  obtain ⟨E,n,rfl⟩ := normal a
  rw [BundleK.evaluation_zero_iff,map_sub,rankBundle,rankBundle]
  have h := congrArg (rankAt ℂ x) ha
  rw [map_sub,constantBundle x E _ (frame E x).toLinearEquiv,pb_of,
    isoK (pullTrivial _ _),map_sub,rankBundle,rankBundle,map_zero] at h
  exact h

local notation "∞" => (OnePoint.infty : S2)
lemma betaZero : pb (ContinuousMap.const S2 ∞) beta = 0 := by
  let a : disk true := ⟨∞,Or.inl rfl⟩
  unfold beta
  rw [map_sub,constantBundle ∞ H.dual 1 (FamilyLoops.DualLine.frameAt true a),pb_of,
    isoK (pullTrivial _ _),sub_self]

def horizontal (X : Type u) [TopologicalSpace X] : C(X × S2,X × S2) :=
  ⟨fun p => (p.1,∞),continuous_fst.prodMk continuous_const⟩
def vertical (x : X) : C(X × S2,X × S2) :=
  ⟨fun p => (x,p.2),continuous_const.prodMk continuous_snd⟩

lemma extendAxes (x : X) : ExtensionProperty (wedge x).sub := by
  intro U _ _ _ f
  let r : C(X × S2,(wedge x).sub) := ⟨fun p => ⟨(x,p.2),Or.inl rfl⟩,by fun_prop⟩
  let s : C(X × S2,(wedge x).sub) := ⟨fun p => ⟨(p.1,∞),Or.inr rfl⟩,by fun_prop⟩
  let g := f.comp r
  refine ⟨extendFace f g s,?_⟩
  intro p
  change f (s p.val) * (g (s p.val).val)⁻¹ * g p.val = f p
  have h (a : (wedge x).sub) (e : a.val.1 = x) : g a.val = f a :=
    congrArg f (Subtype.ext (Prod.ext e.symm rfl))
  rcases p.property with i|i
  · rw [h (s p.val) i,h p i,mul_inv_cancel,one_mul]
  · have e : s p.val = p := Subtype.ext (Prod.ext rfl (Eq.symm i))
    rw [e,mul_assoc,inv_mul_cancel,mul_one]

lemma axes (x : X) (z : smashK x) (f : C(X × S2,X × S2))
    (h : ∀ p, f p ∈ (wedge x).sub) : pb f (forgetR (wedge x) z) = 0 := by
  let P := wedge x
  let q := collapse P.sub P.closed
  have he : q.comp f = ContinuousMap.const (X × S2) (space P).point :=
    ContinuousMap.ext fun p => collapse_on P.closed ⟨_,h p⟩
  change pb f (pb q z.val) = 0
  erw [pb_comp,he]
  exact constantZero _ _ z.property

lemma liftAxes (x : X) (a : K0 (X × S2)) (h : pb (horizontal X) a = 0)
    (v : pb (vertical x) a = 0) : ∃ z, forgetR (wedge x) z = a := by
  let P := wedge x
  let : CompactSpace P.sub := isCompact_iff_compactSpace.mp P.closed.isCompact
  apply kernelLift P
  let j := RelativeKSpec.inc P.sub
  let f := horizontal X
  let g := vertical x
  have d := disjointPull (x,∞) (f.comp j) (g.comp j) j (by
    intro p
    rcases p.property with e|e
    · exact .inl ⟨Prod.ext e rfl,Prod.ext e rfl⟩
    · exact .inr ⟨Prod.ext rfl e,Prod.ext rfl e⟩) a
  have c : pb (ContinuousMap.const P.sub (x,∞)) a = 0 := by
    change pb (f.comp (g.comp j)) a = 0
    rw [← pb_comp,show pb f a = 0 from h,map_zero]
  rw [← pb_comp,← pb_comp,show pb f a = 0 from h,show pb g a = 0 from v,
    map_zero,c,add_zero,add_zero] at d
  exact d.symm

lemma sphereAxes (x : X) (r : K0 S2 →+ K0 (X × S2)) (hr : Pulls ContinuousMap.snd r) :
    pb (horizontal X) (r beta) = 0 ∧ pb (vertical x) (r beta) = r beta := by
  let s : C(X × S2,S2) := ContinuousMap.snd
  let c := ContinuousMap.const S2 ∞
  have a := composition (horizontal X) s _ _ (pb_of _) hr
  have b := composition s c _ _ hr (pb_of _)
  have k := composition (vertical x) s _ _ (pb_of _) hr
  have h : (pb (horizontal X)).comp r = r.comp (pb c) :=
    (BundleGroup.pull (s.comp (horizontal X))).unique a b
  have v : (pb (vertical x)).comp r = r :=
    (BundleGroup.pull s).unique k hr
  exact ⟨(DFunLike.congr_fun h beta).trans
    ((congrArg r betaZero).trans (map_zero r)), DFunLike.congr_fun v beta⟩

lemma coordinateAxes (x : X) (t : Binary.{u}) (ht : TensorRing t)
    (p : K0 X →+ K0 (X × S2)) (r : K0 S2 →+ K0 (X × S2))
    (hp : Pulls ContinuousMap.fst p) (hr : Pulls ContinuousMap.snd r)
    (e : K0 X × K0 X ≃+ K0 (X × S2))
    (he : ∀ a b, e (a,b) = p a + t _ (p b) (r beta)) (a b : K0 X) :
    (pb (horizontal X) (e (a,b)) = 0 ∧ pb (vertical x) (e (a,b)) = 0) ↔
      a = 0 ∧ evaluation ℂ x b = 0 := by
  let f : C(X × S2,X) := ContinuousMap.fst
  let c := ContinuousMap.const X x
  obtain ⟨h,v⟩ := sphereAxes x r hr
  have u : p = pb f := (BundleGroup.pull f).unique hp (pb_of _)
  have hh (z : K0 X) : pb (horizontal X) (p z) = p z := by
    rw [u,pb_comp]; rfl
  have vv (z : K0 X) : pb (vertical x) (p z) = p (pb c z) := by
    rw [u,pb_comp,pb_comp]; rfl
  have i : pb (horizontal X) (e (a,b)) = e (a,0) := by
    rw [he,he,map_add,(ht.natural _ _ (pb_of _)).2,hh,h,map_zero,map_zero,
      map_zero,AddMonoidHom.zero_apply]
  have j : pb (vertical x) (e (a,b)) = e (pb c a,pb c b) := by
    rw [he,he,map_add,(ht.natural _ _ (pb_of _)).2,vv,vv,v]
  rw [i,j,map_eq_zero_iff e e.injective,map_eq_zero_iff e e.injective]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨congrArg Prod.fst h₁,zeroConstant x b (congrArg Prod.snd h₂)⟩
  · rintro ⟨rfl,hb⟩
    exact ⟨rfl,Prod.ext (map_zero _) (constantZero _ _ hb)⟩

lemma reducedOfRing (t : Binary.{u}) (ht : TensorRing t) (ring : ringFormula t) :
    reducedFormula t := by
  intro Y _ _ _ y p r q hp hr hq
  obtain ⟨e,he,_⟩ := ring Y p r hp hr
  let P := wedge y
  let F := forgetR P
  have hi : Function.Injective F := forget_inj P (extendAxes y)
  have eq : q = pb (collapse P.sub P.closed) :=
    (BundleGroup.pull _).unique hq (pb_of _)
  rw [eq]
  refine ⟨hi,?_⟩
  have axis := coordinateAxes y t ht p r hp hr e he
  have lift (a : red y) : ∃ z, F z = e (0,a.val) := by
    obtain ⟨h,v⟩ := (axis 0 a.val).mpr ⟨rfl,a.property⟩
    exact liftAxes y _ h v
  choose g hg using lift
  let G : red y →+ smashK y := AddMonoidHom.mk' g (by
    intro a b
    apply hi
    erw [map_add,hg,hg,hg,← map_add e]
    simp)
  have bij : Function.Bijective G := by
    constructor
    · intro a b h
      change g a = g b at h
      have k := e.injective ((hg a).symm.trans ((congrArg F h).trans (hg b)))
      exact Subtype.ext (congrArg Prod.snd k)
    · intro z
      obtain ⟨⟨a,b⟩,hk⟩ := e.surjective (F z)
      have ax := (axis a b).mp (by
        rw [hk]
        exact ⟨axes y z _ (fun _ => Or.inr rfl),axes y z _ (fun _ => Or.inl rfl)⟩)
      obtain ⟨rfl,hb⟩ := ax
      exact ⟨⟨b,hb⟩,hi ((hg ⟨b,hb⟩).trans hk)⟩
  refine ⟨AddEquiv.ofBijective G bij,fun a => ?_⟩
  change F (g a) = _
  rw [hg,he,map_zero,zero_add]

theorem bott : bottType.{u} := by
  intro t ht
  have r := dualNumbers t ht
  exact ⟨reducedOfRing t ht r,r,fun _ => r,reducedOfRing t ht⟩

end IndexGeometry.TOP05.BottProduct

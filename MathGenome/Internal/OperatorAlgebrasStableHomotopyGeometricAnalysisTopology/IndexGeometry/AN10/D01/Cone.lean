import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Cone
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.SixTerm

noncomputable section
namespace IndexGeometry.AN10.D01.Cone
open StableData.Spec StableOperations ProjectionNormal Groups Basics
open Suspension.Spec SuspendedMatrices IndexMap SuspendedBoundary Algebra GrothendieckAddGroup
open ClutchMap.Spec (Frame loopAt)
open InvertiblePicture (uc)
open SixTerm (T doubled clutchLift)
open scoped CStarAlgebra
universe u
set_option maxHeartbeats 450000
variable {A : Type u} [NonUnitalCStarAlgebra A] {n : ℕ}

theorem extension (A : Type u) [NonUnitalCStarAlgebra A] :
    IsExtension (coneInclusion A) (evOne A) := by
  refine ⟨fun x y h => Subtype.ext (congrArg (fun z : CA A => z.val) h),?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property 1 (by simp)
    · intro h
      refine ⟨⟨x.val,?_⟩,rfl⟩
      rintro t (rfl|ht)
      · exact x.property 0 rfl
      · rw [show t = 1 from ht]
        exact h
  · intro a
    refine ⟨⟨⟨fun t => (t.val : ℂ) • a, by fun_prop⟩,?_⟩,?_⟩
    · intro t ht
      change (t.val : ℂ) • a = 0
      simp [show t = 0 from ht]
    · change ((1 : T).val : ℂ) • a = a
      simp

def shrink (s : T) : SA A →⋆ₙₐ[ℂ] CA A where
  toFun x := ⟨⟨fun t => x.val (s*t), x.val.continuous.comp (continuous_const.mul continuous_id)⟩,
    fun t ht => by
      change x.val (s*t) = 0
      rw [show t = 0 from ht,mul_zero]
      exact x.property 0 (by simp)⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

lemma zeroPush {D : Type u} [NonUnitalCStarAlgebra D] {x : AugMat A n}
    (hx : Rel x) (f : A →⋆ₙₐ[ℂ] D) (hf : ∀ a, f a = 0) : push f x = 1 := by
  have e : push f x = liftM D (eps x) := by
    ext i j : 1
    change Unitization.starMap f (x i j) = algebraMap ℂ (U D) (x i j).fst
    simp [Unitization.starMap_apply,hf]
  exact e.trans ((congrArg (liftM D) hx.2).trans liftOne)

section
variable {D E : Type u} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]

lemma pushRel (f : A →⋆ₙₐ[ℂ] D) {x : AugMat A n} (h : Rel x) :
    Rel (push f x) := ampU f h

lemma pushCont (f : T → A →⋆ₙₐ[ℂ] D) (c : ∀ a, Continuous fun t => f t a)
    (x : AugMat A n) : Continuous fun t => push (f t) x := ampCont f c x

lemma pushComp (f : A →⋆ₙₐ[ℂ] D) (g : D →⋆ₙₐ[ℂ] E) (k : A →⋆ₙₐ[ℂ] E)
    (e : g.comp f = k) (x : AugMat A n) : push k x = push g (push f x) := by
  subst k
  exact ampComp f g x

end

lemma timePush (t : T) (x : AugMat (SA A) n) : atTime n t x = push (ev t) x := rfl

variable {D : Type u} [NonUnitalCStarAlgebra D]
  {i : SA A →⋆ₙₐ[ℂ] D} {π : D →⋆ₙₐ[ℂ] A}

lemma pathLift (h : IsExtension i π)
    (g : T → SA A →⋆ₙₐ[ℂ] D) (cg : ∀ a, Continuous fun s => g s a)
    (g0 : ∀ a, g 0 a = 0) (g1 : i = g 1) (ge : ∀ t, π.comp (g t) = ev t)
    (z : K1 (SA A)) :
    ClutchMap.sigma (SA A) (index (suspension h) z) = z := by
  obtain ⟨⟨n,b,hb⟩,rfl⟩ := Quot.exists_rep z
  let f := fun s : T => push (g s) b
  have c : Continuous f := pushCont g cg b
  have s : f 0 = 1 := zeroPush hb (g 0) g0
  have r : ∀ t, Rel (f t) := fun t => pushRel (g t) hb
  have im (t : T) : push π (f t) = atTime n t b :=
    (pushComp (g t) π (ev t) (ge t) b).symm.trans (timePush t b).symm
  have en : push i b = f 1 := by unfold f; rw [g1]
  obtain ⟨l⟩ := doubled (b:=b) h f c s r im hb en
  exact clutchLift h hb l f c s r im hb en

lemma coneLift (z : K1 (SA A)) :
    ClutchMap.sigma (SA A) (index (suspension (extension A)) z) = z := by
  refine pathLift (extension A) (shrink (A:=A)) ?_ ?_ ?_ ?_ z
  · intro x
    refine Continuous.subtype_mk (f:=fun s : T => (shrink s x).val) ?_ (fun s => (shrink s x).property)
    exact ContinuousMap.continuous_of_continuous_uncurry (fun s => (shrink s x).val)
      (x.val.continuous.comp (continuous_fst.mul continuous_snd))
  · intro x
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change x.val (0*t) = 0
    rw [zero_mul]
    exact x.property 0 (by simp)
  · ext x t
    change x.val t = x.val (1*t)
    rw [one_mul]
  · intro t
    ext x
    change x.val (t*1) = x.val t
    rw [mul_one]

def evaluate (t : T) : CA A →⋆ₙₐ[ℂ] A where
  toFun x := x.val t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

lemma indexPath (h : IsExtension i π)
    (g : T → D →⋆ₙₐ[ℂ] A) (cg : ∀ a, Continuous fun s => g s a)
    (g0 : ∀ a, g 0 a = 0) (g1 : g 1 = π) (ge : ∀ t, (g t).comp i = ev t)
    (z : K1 A) :
    index h z = -((Clutching.suspensionIso A).symm z) := by
  apply (Clutching.suspensionIso A).injective
  rw [map_neg,AddEquiv.apply_symm_apply]
  obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep z
  obtain ⟨l⟩ := liftExists h hx
  let w := fun t : T => push (g t) l.w
  have c : Continuous w := pushCont g cg l.w
  have w0 : w 0 = 1 := zeroPush l.rel (g 0) g0
  have w1 : w 1 = B x (star x) := by unfold w; rw [g1]; exact l.image
  let y := projDown h hx l
  have hy : Projection (U (SA A)) y := isProj h hx l
  have pt (t : T) : atTime (n+n) t y = w t * q (U A) n * star (w t) := by
    have e : atTime (n+n) t y = push (g t) (push i y) :=
      (timePush t y).trans (pushComp i (g t) (ev t) (ge t) y)
    rw [e]
    unfold y
    rw [projImage h hx l,pair,map_mul,map_mul,map_star,pushQ]
  have start : atTime (n+n) 0 y = q (U A) n := by
    rw [pt,w0,star_one,one_mul,mul_one]
  have fr : Frame y w := by
    refine ⟨c,w0,fun t => ⟨pushRel (g t) l.rel,?_⟩⟩
    change w t * atTime (n+n) 0 y * star (w t) = atTime (n+n) t y
    rw [start,pt]
  have eq : liftM (SA A) (eps y) = q (U (SA A)) n := by
    apply loopExt
    intro t
    exact (Clutching.liftAt (eps y) t).trans
      (((endpoint y 0 (by simp)).symm.trans start).trans (pushQ (ev (A:=A) t)).symm)
  have hp := liftP (A:=SA A) (epsP hy)
  have hz : (index h (uc _ hx)).val = of (v hy) - of (v hp) :=
    (IndexMap.formula h hx l).trans
      (congrArg (fun a => of (v hy) - of a) (vcongr (pq _ _) hp eq.symm))
  obtain ⟨ha,ea⟩ := ClutchMap.diagonal hy _ hp hz start fr _ _ w1
  exact ea.trans ((Classical.choice (unitaryGroup A)).neg ⟨n,x,hx⟩)

lemma odd (z : K1 A) :
    index (extension A) z = -((Clutching.suspensionIso A).symm z) :=
  indexPath (extension A) (evaluate (A:=A)) (fun a => a.val.continuous)
    (fun a => a.property 0 rfl) rfl (fun _ => rfl) z

theorem cone : Spec.cone.{u} := by
  refine ⟨suspension,projectionMonoid,scalarRank,unitaryGroup,@index,?_,
    Bott.bottIso,Clutching.suspensionIso,?_,?_,@delta,?_,?_⟩
  · intro I D E _ _ _ i π h n x hx
    obtain ⟨l⟩ := liftExists h hx
    refine ⟨⟨l.w,l.rel,l.image⟩,?_⟩
    intro w hw e
    let k : IndexMap.Lift π x := ⟨w,hw,e⟩
    rw [q_eq,q_eq]
    exact ⟨_,isProj h hx k,pq _ _,projImage h hx k,IndexMap.formula h hx k⟩
  · intro A _ a n x hx _ e
    exact ⟨_,BottMap.loopRel hx,BottMap.formula a hx e,
      fun t => (BottMap.valueEq _ t).trans (BottMap.atLoop hx t)⟩
  · intro A _ n x hx
    exact ⟨ClutchMap.existsFrame hx,fun z hp e w hw =>
      ⟨ClutchMap.endRel hx hw,ClutchMap.formula hx z hp e hw⟩⟩
  · intros
    rfl
  · intro A _
    exact ⟨extension A,fun z => coneLift (Bott.bottIso A z),odd⟩

end IndexGeometry.AN10.D01.Cone

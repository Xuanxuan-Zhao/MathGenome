import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPullbackLES
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPathFib

noncomputable section
universe u
open scoped unitInterval
open P202Specs.Topology P202.Topology
namespace JointTopology.Homotopy.HPullbackLES
open Spec HCG C1_8.Spec C1_4.Spec HCGMaps
variable {U V D : Type u} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace D]
  {a : U} {b : V} {d : D}
set_option maxHeartbeats 800000

theorem productPi (a : U) (b : V) (n : ℕ) : Function.Bijective (coords a b n) := by
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := cubeClass_surjective x
    obtain ⟨y,rfl⟩ := cubeClass_surjective y
    obtain ⟨H⟩ := (higherClassEquality (n+1) U a (cubeMap (fst a b) x)
      (cubeMap (fst a b) y)).mp (congrArg Prod.fst h)
    obtain ⟨G⟩ := (higherClassEquality (n+1) V b (cubeMap (snd a b) x)
      (cubeMap (snd a b) y)).mp (congrArg Prod.snd h)
    apply (higherClassEquality _ _ _ _ _).mpr
    exact ⟨{
      toFun := fun z => pair (H z) (G z)
      continuous_toFun := liftContinuous (H.continuous.prodMk G.continuous)
      map_zero_left := fun z => congrArg₂ pair (H.map_zero_left z) (G.map_zero_left z)
      map_one_left := fun z => congrArg₂ pair (H.map_one_left z) (G.map_one_left z)
      prop' := fun t z hz => congrArg₂ pair (H.prop' t z hz) (G.prop' t z hz)
    }⟩
  · rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := cubeClass_surjective x
    obtain ⟨y,rfl⟩ := cubeClass_surjective y
    let z : CubeMap (n+1) (pair a b) :=
      ⟨⟨_,liftContinuous (x.val.continuous.prodMk y.val.continuous)⟩,
        fun t ht => congrArg₂ pair (GenLoop.boundary x t ht) (GenLoop.boundary y t ht)⟩
    exact ⟨cubeClass z,rfl⟩

def rev (D : Type u) [TopologicalSpace D] : C(pathSpace D,pathSpace D) :=
  ⟨fun w => forgetK.symm ⟨fun t => forgetK w (σ t),
      (forgetK w).continuous.comp unitInterval.continuous_symm⟩,
    (paths _).2 ((eval D).comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))⟩

theorem endsCont (D : Type u) [TopologicalSpace D] : Continuous (ends (D := D)) :=
  liftContinuous (((eval D).comp (continuous_id.prodMk continuous_const)).prodMk
    ((eval D).comp (continuous_id.prodMk continuous_const)))

abbrev ep (D : Type u) [TopologicalSpace D] : C(pathSpace D,kProd D D) := ⟨ends,endsCont D⟩

theorem liftEnds {A : Type u} [TopologicalSpace A] [Generated A]
    (w : C(A,pathSpace D)) (h : C(A × I,kProd D D))
    (seam : ∀ x, ends (w x) = h (x,0)) :
    ∃ L : C(A × I,pathSpace D), (∀ x, L (x,0) = w x) ∧ ∀ z, ends (L z) = h z := by
  let l : C(A × I,D) := ⟨_, (forgetCont.comp h.continuous).fst⟩
  let r : C(A × I,D) := ⟨_, (forgetCont.comp h.continuous).snd⟩
  obtain ⟨F,F0,hF⟩ := HCGMaps.append w r
    (fun x => congrArg (fun z => (forgetK z).2) (seam x))
  have start (x : A) (t : I) : forgetK (F (x,t)) 0 = l (x,0) :=
    ((hF x t 0).1 0 (by simp)).trans (congrArg (fun z => (forgetK z).1) (seam x))
  -- The intermediate path depends on the final time. Use this time as a parameter.
  let := generatedProduct A I
  let l' : C((A × I) × I,D) :=
    ⟨fun p => l (p.1.1,p.2), l.continuous.comp (continuous_fst.fst.prodMk continuous_snd)⟩
  have hs (z : A × I) : forgetK (rev D (F z)) 1 = l' (z,0) := by
    change forgetK (F z) (σ 1) = _
    rw [unitInterval.symm_one]
    exact start _ _
  obtain ⟨G,G0,hG⟩ := HCGMaps.append ((rev D).comp F) l' hs
  refine ⟨(rev D).comp (G.comp ⟨fun z => (z,z.2),continuous_id.prodMk continuous_snd⟩),?_,?_⟩
  · intro x
    change rev D (G ((x,0),0)) = _
    rw [G0,ContinuousMap.comp_apply,F0]
    apply forgetK.injective
    apply ContinuousMap.ext
    intro s
    exact congrArg (fun t : I => forgetK (w x) t) (unitInterval.symm_symm s)
  · rintro ⟨x,t⟩
    apply forgetK.injective
    apply Prod.ext
    · change forgetK (G ((x,t),t)) (σ 0) = _
      rw [unitInterval.symm_zero]
      exact (hG (x,t) t 1).2 t (by simp)
    · change forgetK (G ((x,t),t)) (σ 1) = _
      rw [unitInterval.symm_one]
      refine ((hG (x,t) t 0).1 0 (by simp)).trans ?_
      change forgetK (F (x,t)) (σ 0) = _
      rw [unitInterval.symm_zero]
      exact (hF x t 1).2 t (by simp)

theorem serreEnds (D : Type u) [TopologicalSpace D] : C1_5.IsSerreFibration (ep D) := by
  intro m h w seam
  let A := ULift.{u} (UnitCube m)
  let W : C(A,pathSpace D) := ⟨_,w.continuous.comp continuous_uliftDown⟩
  let H : C(A × I,kProd D D) := ⟨fun z => h (forgetK.symm (z.1.down,z.2)),
    h.continuous.comp ((product (UnitCube m) I).comp
      ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd))⟩
  obtain ⟨L,h0,hL⟩ := liftEnds W H (fun z => seam z.down)
  exact ⟨⟨fun z => L (ULift.up (forgetK z).1,(forgetK z).2),
    L.continuous.comp ((continuous_uliftUp.comp forgetCont.fst).prodMk forgetCont.snd)⟩,
    fun x => h0 (ULift.up x), fun x t => hL (ULift.up x,t)⟩

theorem factorDifference {A B G : Type u} [Group A] [Group B] [Group G]
    (c : A →* G × G) (hc : Function.Bijective c)
    (δ : A → B) (mul : ∀ x y, δ (x*y) = δ x * δ y)
    (sur : Function.Surjective δ) (ker : ∀ x, δ x = 1 ↔ (c x).1 = (c x).2) :
    ∃ θ : B ≃* G, ∀ x, θ (δ x) = (c x).1⁻¹ * (c x).2 := by
  let e := MulEquiv.ofBijective c hc
  let j : G →* A := e.symm.toMonoidHom.comp ((1 : G →* G).prod (MonoidHom.id G))
  have hj (x : G) : c (j x) = (1,x) := e.apply_symm_apply (1,x)
  let m : G →* B := MonoidHom.mk' (fun x => δ (j x))
    (fun x y => by rw [map_mul,mul])
  have formula (x : A) : m ((c x).1⁻¹ * (c x).2) = δ x := by
    let y := (c x).1⁻¹ * (c x).2
    obtain ⟨z,hz⟩ := hc.2 ((c x).1,(c x).1)
    have eq : x = z * j y := by
      apply hc.1
      rw [map_mul,hz,hj]
      exact Prod.ext (mul_one _).symm (mul_inv_cancel_left _ _).symm
    exact (show δ x = δ (j y) from calc
      δ x = δ (z * j y) := congrArg δ eq
      _ = δ (j y) := by rw [mul,(ker z).2 (by rw [hz]),one_mul]).symm
  have bij : Function.Bijective m := by
    constructor
    · apply (injective_iff_map_eq_one m).2
      intro x hx
      have h := (ker (j x)).1 hx
      rw [hj] at h
      exact h.symm
    · intro b
      obtain ⟨x,rfl⟩ := sur b
      exact ⟨_,formula x⟩
  exact ⟨(MulEquiv.ofBijective m bij).symm, fun x =>
    (MulEquiv.ofBijective m bij).symm_apply_eq.mpr (formula x).symm⟩

def sectionPath [Generated D] (d : D) : PointedMap D (pathSpace D) d (base d) :=
  ⟨⟨base,liftContinuous (ContinuousMap.continuous_of_continuous_uncurry
    (fun x : D => ContinuousMap.const I x) continuous_fst)⟩,rfl⟩

def startMap (d : D) := (fst d d).comp (proj (ep D) (base d))

theorem retractPath [Generated D] (d : D) (n : ℕ) (x : HigherPi (n+1) (pathSpace D) (base d)) :
    higherInduced n (sectionPath d) (higherInduced n (startMap d) x) = x := by
  obtain ⟨S,hS⟩ := shorten D
  have H : ((sectionPath d).comp (startMap d)).BasedHomotopy (PointedMap.id (base d)) := {
    toFun := fun p => S (p.2,p.1)
    continuous_toFun := S.continuous.comp continuous_swap
    map_zero_left := fun w => forgetK.injective (ContinuousMap.ext fun t =>
      (hS w 0 t).trans (by rw [zero_mul]; rfl))
    map_one_left := fun w => forgetK.injective (ContinuousMap.ext fun t =>
      (hS w 1 t).trans (by rw [one_mul]; rfl))
    prop' := by
      rintro t w (rfl : w = base d)
      exact forgetK.injective (ContinuousMap.ext (fun s => hS (base d) t s)) }
  have h := higherBasedHomotopy n _ _ _ _ _ _ ⟨H⟩
  rw [higherInduced_comp,higherInduced_id] at h
  exact DFunLike.congr_fun h x

theorem sectionCoords [Generated D] (d : D) (n : ℕ) (x : HigherPi (n+1) D d) :
    coords d d n (higherInduced n (proj (ep D) (base d))
      (higherInduced n (sectionPath d) x)) = (x,x) := by
  obtain ⟨x,rfl⟩ := cubeClass_surjective x
  rfl

theorem epMono [Generated D] (d : D) (n : ℕ) :
    Function.Injective (higherInduced n (proj (ep D) (base d))) := by
  intro x y h
  rw [← retractPath d n x,← retractPath d n y]
  obtain ⟨x,rfl⟩ := cubeClass_surjective x
  obtain ⟨y,rfl⟩ := cubeClass_surjective y
  exact congrArg (fun z => higherInduced n (sectionPath d) (higherInduced n (fst d d) z)) h

theorem epRange [Generated D] (d : D) (n : ℕ) (x : HigherPi (n+1) (kProd D D) (pair d d)) :
    x ∈ Set.range (higherInduced n (proj (ep D) (base d))) ↔
    (coords d d n x).1 = (coords d d n x).2 := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [← retractPath d n z,sectionCoords]
  · intro h
    refine ⟨higherInduced n (sectionPath d) (coords d d n x).1,(productPi d d n).1 ?_⟩
    rw [sectionCoords]
    exact Prod.ext rfl h

theorem trivialPi (a : U) (b : V) (ha : simple a) (hb : simple b)
    (x y : HigherPi 1 (kProd U V) (pair a b)) : x = y :=
  (productPi a b 0).1 (Prod.ext (ha.2.elim _ _) (hb.2.elim _ _))

theorem productConnected (a : U) (b : V) (ha : simple a) (hb : simple b)
    (x : PathComponents (kProd U V)) : x = ZerothHomotopy.mk (pair a b) := by
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective x
  obtain ⟨p⟩ : Joined (forgetK x).1 a :=
    Quotient.exact (ha.1.elim (ZerothHomotopy.mk (forgetK x).1) (ZerothHomotopy.mk a))
  obtain ⟨q⟩ : Joined (forgetK x).2 b :=
    Quotient.exact (hb.1.elim (ZerothHomotopy.mk (forgetK x).2) (ZerothHomotopy.mk b))
  exact ZerothHomotopy.sound ⟨⟨_,liftContinuous (p.continuous.prodMk q.continuous)⟩,
    congrArg₂ pair p.source q.source,congrArg₂ pair p.target q.target⟩

theorem loopsConnected (d : D) (hd : simple d) (z : F (ep D) (base d)) :
    Joined z (pt (ep D) (base d)) := by
  obtain ⟨L,_,_,_,_,_,_,_,_,_,last,_⟩ := C1_8.sequence (ep D) (serreEnds D) (base d)
  obtain ⟨S,hS⟩ := shorten D
  have path (w : F (ep D) (base d)) : Joined w.val (base d) := by
    have h : forgetK w.val 0 = d := congrArg (fun v => (forgetK v).1) w.property
    apply Joined.symm
    refine ⟨⟨⟨fun t => S (w.val,t), S.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      forgetK.injective (ContinuousMap.ext fun t => ?_),
      forgetK.injective (ContinuousMap.ext fun t => ?_)⟩⟩
    · exact (hS w.val 0 t).trans (by rw [zero_mul]; exact h)
    · exact (hS w.val 1 t).trans (by rw [one_mul])
  have reach (w : F (ep D) (base d)) := (last (ZerothHomotopy.mk w)).2
    (ZerothHomotopy.sound (path w).some)
  obtain ⟨x,hx⟩ := reach z
  obtain ⟨y,hy⟩ := reach (pt (ep D) (base d))
  exact Quotient.exact (hx.symm.trans ((congrArg _ (trivialPi d d hd hd x y)).trans hy))

theorem universal [Generated D] (d : D) :
    ∃ L : Comparison (ep D) (base d), lifts (ep D) (base d) L ∧
    ∀ n, ∃ θ : HigherPi (n+1) (F (ep D) (base d)) (pt (ep D) (base d)) ≃* HigherPi (n+2) D d,
      ∀ x, θ (delta (ep D) (base d) L n x) =
        (coords d d (n+1) x).1⁻¹ * (coords d d (n+1) x).2 := by
  obtain ⟨L,hL,_,_,_,mul,ex₁,ex₂,ex₃,_⟩ := C1_8.sequence (ep D) (serreEnds D) (base d)
  refine ⟨L,hL,fun n => factorDifference _ (productPi d d (n+1)) _ (mul n) ?_ ?_⟩
  · intro x
    apply (ex₁ n x).2
    apply epMono d n
    exact ((ex₂ n _).1 ⟨x,rfl⟩).trans (map_one (higherInduced n (proj (ep D) (base d)))).symm
  · intro x
    exact (ex₃ n x).symm.trans (epRange d (n+1) x)

variable (f : PointedMap U D a d) (g : PointedMap V D b d)
theorem alongCont : Continuous (along f g) :=
  liftContinuous ((f.map.continuous.comp forgetCont.fst).prodMk
    (g.map.continuous.comp forgetCont.snd))

abbrev Q := projection f g (endsCont D) (alongCont f g)
abbrev O := origin f g (endsCont D) (alongCont f g)
abbrev T := triples f g (endsCont D) (alongCont f g)
abbrev R := F (Q f g) (O f g)
abbrev Ω (d : D) := F (ep D) (base d)

def back (z : Ω d) : R f g :=
  ⟨forgetK.symm ⟨(z.val,pair a b), z.property.trans (forgetK (O f g)).property⟩,rfl⟩

theorem backCont {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {w : X → Ω d} (hw : Continuous w) : Continuous (back f g ∘ w) :=
  Continuous.subtype_mk (liftContinuous (Continuous.subtype_mk
    (((continuous_subtype_val.comp hw)).prodMk continuous_const) _)) _

def track : PointedMap (T f g) (pathSpace D) (O f g) (base d) :=
  ⟨⟨fun z => (forgetK z).val.1,(continuous_subtype_val.comp forgetCont).fst⟩,rfl⟩
def baseMap : PointedMap (kProd U V) (kProd D D) (pair a b) (pair d d) :=
  ⟨⟨_,alongCont f g⟩,congrArg₂ pair f.point g.point⟩

variable (r : PointedMap (R f g) (Ω d) (pt (Q f g) (O f g)) (pt (ep D) (base d)))
  (hr : ∀ z, (r.map z).val = (forgetK z.val).val.1)
include hr in
theorem backLeft (z : R f g) : back f g (r.map z) = z :=
  Subtype.ext (forgetK.injective (Subtype.ext (Prod.ext (hr z) z.property.symm)))

include hr in
theorem fiberPi (n : ℕ) : Function.Bijective (higherInduced n r) := by
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := cubeClass_surjective x
    obtain ⟨y,rfl⟩ := cubeClass_surjective y
    obtain ⟨H⟩ := (higherClassEquality _ _ _ (cubeMap r x) (cubeMap r y)).mp h
    apply (higherClassEquality _ _ _ _ _).mpr
    exact ⟨{
      toFun := back f g ∘ H
      continuous_toFun := backCont f g H.continuous
      map_zero_left := fun z => (congrArg (back f g) (H.map_zero_left z)).trans
        (backLeft f g r hr (x.val z))
      map_one_left := fun z => (congrArg (back f g) (H.map_one_left z)).trans
        (backLeft f g r hr (y.val z))
      prop' := fun t z hz => (congrArg (back f g) (H.prop' t z hz)).trans
        (backLeft f g r hr (x.val z))
    }⟩
  · intro x
    obtain ⟨x,rfl⟩ := cubeClass_surjective x
    let y : CubeMap (n+1) (pt (Q f g) (O f g)) :=
      ⟨⟨_, backCont f g x.val.continuous⟩,fun z hz =>
        congrArg (back f g) (GenLoop.boundary x z hz)⟩
    refine ⟨cubeClass y,?_⟩
    change cubeClass (cubeMap r y) = cubeClass x
    exact congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun z =>
      Subtype.ext (hr (y.val z))))

include hr in
theorem fiberConnected (hd : simple d) (z : R f g) :
    Joined z (pt (Q f g) (O f g)) := by
  obtain ⟨p⟩ := loopsConnected d hd (r.map z)
  exact ⟨⟨⟨_,backCont f g p.continuous⟩,
    (congrArg (back f g) p.source).trans (backLeft f g r hr z),
    congrArg (back f g) p.target⟩⟩

theorem baseFormula (n : ℕ) (x : HigherPi (n+2) (kProd U V) (pair a b)) :
    (coords d d (n+1) (higherInduced (n+1) (baseMap f g) x)).1⁻¹ *
      (coords d d (n+1) (higherInduced (n+1) (baseMap f g) x)).2 =
    diff f g n (coords a b (n+1) x) := by
  obtain ⟨x,rfl⟩ := cubeClass_surjective x
  rfl

theorem result : Spec.result.{u} := by
  intro U V D _ _ _ _ _ _ a b d f g hu hv hd
  have hq : C1_5.IsSerreFibration (Q f g) := by
    intro m
    let := raiseProbes.{0,u} (kProd (Fin m → I) I)
    exact HPathFib.pullbackLifting (ep D) (⟨_,alongCont f g⟩ : C(kProd U V,kProd D D))
      (Fin m → I) (serreEnds D m)
  obtain ⟨L,hL,hθ⟩ := universal d
  obtain ⟨M,hM,_,_,_,_,ex₁,ex₂,ex₃,_,_,ex₀⟩ := C1_8.sequence (Q f g) hq (O f g)
  obtain ⟨r,hr,_,_,_,_,nat,_⟩ := C1_8.natural (Q f g) (ep D) (O f g) (base d)
    M L hM hL (track f g) (baseMap f g) (fun z => (forgetK z).property)
  have bij := fiberPi f g r hr
  have formula (n : ℕ) :
      ∃ θ : HigherPi (n+1) (Ω d) (pt (ep D) (base d)) ≃* HigherPi (n+2) D d,
      (∀ x, θ (delta (ep D) (base d) L n x) =
        (coords d d (n+1) x).1⁻¹ * (coords d d (n+1) x).2) ∧
      ∀ x, θ (higherInduced n r (delta (Q f g) (O f g) M n x)) =
        diff f g n (coords a b (n+1) x) := by
    obtain ⟨θ,h⟩ := hθ n
    exact ⟨θ,h,fun x => (congrArg θ (nat n x).symm).trans
      ((h _).trans (baseFormula f g n x))⟩
  refine ⟨endsCont D,alongCont f g,inferInstance,inferInstance,inferInstance,inferInstance,
    serreEnds D,hq,productPi a b,L,M,r,hL,hM,hr,bij,formula,?_⟩
  intro sur
  have onto (n : ℕ) : Function.Surjective (delta (Q f g) (O f g) M n) := by
    intro y
    obtain ⟨θ,_,rule⟩ := formula n
    obtain ⟨z,hz⟩ := sur n (θ (higherInduced n r y))
    obtain ⟨x,rfl⟩ := (productPi a b (n+1)).2 z
    exact ⟨x,(bij n).1 (θ.injective ((rule x).trans hz))⟩
  have mono (n : ℕ) : Function.Injective (higherInduced n (proj (Q f g) (O f g))) := by
    apply (injective_iff_map_eq_one _).2
    intro x hx
    obtain ⟨y,hy⟩ := (ex₂ n x).2 hx
    exact hy.symm.trans ((ex₁ n y).1 (onto n y))
  have connected (x : PathComponents (T f g)) : x = ZerothHomotopy.mk (O f g) := by
    obtain ⟨y,rfl⟩ := (ex₀ x).2 (productConnected a b hu hv _)
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective y
    exact ZerothHomotopy.sound ((fiberConnected f g r hr hd y).some.map continuous_subtype_val)
  refine ⟨⟨⟨fun x y => (connected x).trans (connected y).symm⟩,
    ⟨fun x y => mono 0 (trivialPi a b hu hv _ _)⟩⟩,?_⟩
  intro n
  refine ⟨(productPi a b (n+1)).1.comp (mono (n+1)),?_⟩
  intro z
  obtain ⟨x,rfl⟩ := (productPi a b (n+1)).2 z
  obtain ⟨θ,_,rule⟩ := formula n
  have rangeEq : coords a b (n+1) x ∈ Set.range (onGroups f g (endsCont D) (alongCont f g) (n+1)) ↔
      x ∈ Set.range (higherInduced (n+1) (proj (Q f g) (O f g))) :=
    ⟨fun ⟨y,hy⟩ => ⟨y,(productPi a b (n+1)).1 hy⟩,
     fun ⟨y,hy⟩ => ⟨y,congrArg (coords a b (n+1)) hy⟩⟩
  refine rangeEq.trans ((ex₃ n x).trans ?_)
  let m := θ.toMonoidHom.comp (higherInduced n r)
  have inj : Function.Injective m := θ.injective.comp (bij n).1
  exact ⟨fun h => (rule x).symm.trans ((congrArg m h).trans (map_one m)),
    fun h => inj (((rule x).trans h).trans (map_one m).symm)⟩

end JointTopology.Homotopy.HPullbackLES

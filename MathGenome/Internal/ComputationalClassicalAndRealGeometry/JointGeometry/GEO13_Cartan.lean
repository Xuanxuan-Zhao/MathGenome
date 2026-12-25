import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cartan
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Squares
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan_FourTensor
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan_ProductDiagonal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan_ResolutionDiagonal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan_AcyclicModels
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.AlexanderDuality
import Batteries.Tactic.OpenPrivate

set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open JointGeometry.HigherDiagonals.Specs (F₂ Operation Coherent diagonal)
open JointGeometry.Homology.Specs
open JointGeometry.Squares.Specs
open P202Specs.AlexanderWhitney (productSpace firstProjection secondProjection)
open P202Specs.CupProduct (Cochain delta cocycleValue hPullback)
open P202Specs.RelativeCupProduct (relativeCocycleValue)
open P202Specs.CohomologyPairs (cochainSequence ordinaryCochainsEquiv)
open P202Specs.ChainLES (DegreewiseShortExact)
open JointGeometry.SpaceCofibers.Specs (PairConnecting)

universe w

namespace JointGeometry.Cartan

open JointGeometry.Cartan.Specs

private theorem pullback_regrade {X Y : TopCat.{w}} (f : X ⟶ Y)
    {p q : ℕ} (h : p = q) (a : HC F₂ Y p) :
    hPullback F₂ f q (regrade (fun k => HC F₂ Y k) h a) =
      regrade (fun k => HC F₂ X k) h (hPullback F₂ f p a) := by
  subst q
  rfl

private theorem pullback_external (X : TopCat.{w}) (p q : ℕ)
    (a : HC F₂ X p) (b : HC F₂ X q) :
    hPullback F₂ (diagonal X) (p+q) (cohomologyCross F₂ X X p q a b) =
      cup F₂ X p q a b := by
  have hnat := P202.CupProduct.represented_product_natural F₂
    (P202.CupProduct.hCup F₂) (P202.CupProduct.hCup_represents F₂)
    (diagonal X) p q (hPullback F₂ (firstProjection X X) p a)
    (hPullback F₂ (secondProjection X X) q b)
  change hPullback F₂ (diagonal X) (p+q) (cohomologyCross F₂ X X p q a b) = _
  refine hnat.trans ?_
  have h₁ : diagonal X ≫ firstProjection X X = 𝟙 X := rfl
  have h₂ : diagonal X ≫ secondProjection X X = 𝟙 X := rfl
  have compId (n : ℕ) (g : productSpace X X ⟶ X)
      (hg : diagonal X ≫ g = 𝟙 X) (u : HC F₂ X n) :
      hPullback F₂ (diagonal X) n (hPullback F₂ g n u) = u := by
    let H := cohomologyFunctor F₂ (n : ℤ)
    change (H.map g.op ≫ H.map (diagonal X).op) u = u
    rw [← H.map_comp, ← op_comp, hg, op_id, H.map_id]
    rfl
  rw [compId p _ h₁, compId q _ h₂]
  rfl

/-- Pulling external Cartan back along the diagonal gives internal Cartan. -/
theorem internal_of_external {D : ∀ i, Operation.{w} i}
    {A : AbsoluteFamily.{w}} {R : RelativeFamily.{w}} {U : ReducedFamily.{w}}
    (laws : Laws D A R U) (h : External A) : Internal A := by
  intro X p q j a b
  have e := congrArg (hPullback F₂ (diagonal X) ((p+q)+j)) (h X X p q j a b)
  have en : hPullback F₂ (diagonal X) (p+q+j)
      (A (productSpace X X) (p+q) j (cohomologyCross F₂ X X p q a b)) =
        A X (p+q) j (cup F₂ X p q a b) :=
    (laws.absolute_natural (diagonal X) (p+q) j _).symm.trans
      (congrArg (A X (p+q) j) (pullback_external X p q a b))
  refine en.symm.trans (e.trans ?_)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (pullback_regrade (diagonal X) (cartanDegree p q j i) _).trans
    (congrArg (regrade (fun k => HC F₂ X k) (cartanDegree p q j i))
      (pullback_external X _ _ _ _))

private abbrev restrictCochain {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :=
  P202Specs.CupProduct.pullback F₂ f n

private theorem primitive_restrict (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {X Y : TopCat.{w}} (f : X ⟶ Y) {n j i : ℕ} (hi : i = (n+1)-j) (hh : (n+1)+(n+1) = (n+j+1)+i)
    (c : Cochain F₂ Y n) (hc : restrictCochain f (n+1) (delta F₂ Y n c) = 0) :
    restrictCochain f (n+j)
        (Squares.squarePrimitive D hh c) =
      squareCochain D X n j (restrictCochain f n c) := by
  cases i with
  | zero =>
    have h : ¬ j ≤ n := by omega
    simp only [Squares.squarePrimitive, squareCochain, dite_eq_right h]
    rw [Squares.singularCupI_natural D hD, hc, Squares.singularCupI_zero_right]
  | succ i =>
    have h : j ≤ n := by omega
    have ei : n-j = i := by omega
    simp only [Squares.squarePrimitive, map_add, Squares.singularCupI_natural D hD, hc,
      Squares.singularCupI_zero_right, zero_add, squareCochain, dite_eq_left h]
    subst i
    rfl

private theorem cast_singularCupI (D : ∀ i, Operation.{w} i)
    {X : TopCat.{w}} {p q m m' i : ℕ} (e : m = m')
    (h : p+q = m+i) (h' : p+q = m'+i) (a : Cochain F₂ X p) (b : Cochain F₂ X q) :
    cast (congrArg (Cochain F₂ X) e) (Squares.singularCupI D h a b) =
      Squares.singularCupI D h' a b := by
  subst m'
  rfl

private theorem delta_primitive (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X : TopCat.{w}) {n j m : ℕ} (hj : j ≤ n+1) (hm : m+1 = (n+1)+j)
    (c : Cochain F₂ X n) :
    delta F₂ X m (Squares.squarePrimitive D (n := n) (m := m) (i := (n+1)-j) (by omega) c) =
      cast (congrArg (Cochain F₂ X) hm.symm) (squareCochain D X (n+1) j (delta F₂ X n c)) := by
  rw [squareCochain, dite_eq_left hj, Squares.singularCupI_self_boundary D hD]
  exact (cast_singularCupI D hm.symm _ _ _ _).symm

open P202Specs.CohomologyPairs (relativeToAbsolute restriction)
open P202.RelativeCupProduct (relativeValueLinear cycleOfElement iCycles_cycleOfElement)

private theorem restriction_coordinates (P : Pair.{w}) (n : ℕ)
    (x : (AComplex P.space).X (n : ℤ)) :
    ordinaryCochainsEquiv F₂ F₂ P.sub n ((restriction F₂ F₂ P).f (n : ℤ) x) =
      restrictCochain P.inclusion n (ordinaryCochainsEquiv F₂ F₂ P.space n x) :=
  P202.CupProduct.ordinaryCochainsEquiv_pullback F₂ P.inclusion n x

private theorem connecting_representative (P : Pair.{w})
    (h : DegreewiseShortExact (cochainSequence F₂ F₂ P))
    (n : ℕ) (a : (AComplex P.sub).cycles (n : ℤ)) (c : Cochain F₂ P.space n)
    (hc : restrictCochain P.inclusion n c = cocycleValue F₂ P.sub n a) :
    ∃ b : (RComplex P).cycles ((n+1 : ℕ) : ℤ),
      PairConnecting F₂ P h n ((AComplex P.sub).homologyπ (n : ℤ) a) =
        (RComplex P).homologyπ ((n+1 : ℕ) : ℤ) b ∧
      relativeCocycleValue F₂ P (n+1) b = delta F₂ P.space n c := by
  let S := cochainSequence F₂ F₂ P
  let t : ℤ := ((n+1 : ℕ) : ℤ)
  let z := (AComplex P.sub).iCycles (n : ℤ) a
  let x := (ordinaryCochainsEquiv F₂ F₂ P.space n).symm c
  have hx : S.g.f (n : ℤ) x = z := by
    apply (ordinaryCochainsEquiv F₂ F₂ P.sub n).injective
    change ordinaryCochainsEquiv F₂ F₂ P.sub n ((restriction F₂ F₂ P).f (n : ℤ) x) = _
    rw [restriction_coordinates, LinearEquiv.apply_symm_apply]
    exact hc
  have hz : S.X₃.d (n : ℤ) t z = 0 :=
    congrArg (fun f : (AComplex P.sub).cycles (n : ℤ) ⟶ (AComplex P.sub).X t => f a)
      ((AComplex P.sub).iCycles_d (n : ℤ) t)
  have hd : S.g.f t (S.X₂.d (n : ℤ) t x) = 0 := by
    calc
      _ = S.X₃.d (n : ℤ) t (S.g.f (n : ℤ) x) :=
        congrArg (fun f : S.X₂.X (n : ℤ) ⟶ S.X₃.X t => f x) (S.g.comm _ _).symm
      _ = 0 := by rw [hx, hz]
  obtain ⟨y, hy⟩ := ((S.map (HomologicalComplex.eval _ _ t)).exact_iff_of_hasForget.mp
    (h t).exact) _ hd
  change S.f.f t y = S.X₂.d (n : ℤ) t x at hy
  have hs := HomologicalComplex.shortExact_of_degreewise_shortExact S h
  have hclosed := hs.d_eq_zero_of_f_eq_d_apply (i := (n : ℤ)) (j := t) x y hy
  let b := cycleOfElement F₂ (RComplex P) (n+1) y (hclosed ((n+2 : ℕ) : ℤ))
  refine ⟨b, ?_, ?_⟩
  · have rel : (ComplexShape.up ℤ).Rel (n : ℤ) t := by
      change (n : ℤ) + 1 = t
      rfl
    have e := P202.ChainLES.lift_formula S h (n : ℤ) t rel z hz x hx y hy (hclosed _)
    unfold P202Specs.ChainLES.cycleClass at e
    change PairConnecting F₂ P h n ((AComplex P.sub).homologyπ (n : ℤ) _) =
      (RComplex P).homologyπ t _ at e
    convert e using 2
    · congr 1
      apply (ModuleCat.mono_iff_injective ((AComplex P.sub).iCycles (n : ℤ))).mp inferInstance
      exact ((AComplex P.sub).i_cyclesMk _ t _ _).symm
    · apply (ModuleCat.mono_iff_injective ((RComplex P).iCycles t)).mp inferInstance
      rw [iCycles_cycleOfElement]
      exact ((RComplex P).i_cyclesMk _ _ _ _).symm
  · change relativeValueLinear F₂ P (n+1) ((RComplex P).iCycles t b) = _
    dsimp only [b, t] at *
    rw [iCycles_cycleOfElement]
    change ordinaryCochainsEquiv F₂ F₂ P.space (n+1) (S.f.f _ y) = _
    rw [hy]
    exact (P202.CupProduct.ordinaryCochainsEquiv_d F₂ P.space n x).trans
      (congrArg (delta F₂ P.space n) ((ordinaryCochainsEquiv F₂ F₂ P.space n).apply_symm_apply c))

private theorem relativeCocycleValue_injective (P : Pair.{w})
    (h : DegreewiseShortExact (cochainSequence F₂ F₂ P)) (n : ℕ) :
    Function.Injective (relativeCocycleValue F₂ P n) := by
  intro a b hab
  apply (ModuleCat.mono_iff_injective ((RComplex P).iCycles (n : ℤ))).mp inferInstance
  have hmono := (h (n : ℤ)).mono_f
  apply (ModuleCat.mono_iff_injective ((cochainSequence F₂ F₂ P).f.f (n : ℤ))).mp hmono
  exact (ordinaryCochainsEquiv F₂ F₂ P.space n).injective hab

private def castRelativeCycle (P : Pair.{w}) {p q : ℕ} (h : p = q)
    (a : (RComplex P).cycles (p : ℤ)) : (RComplex P).cycles (q : ℤ) :=
  regrade (fun k => (RComplex P).cycles k) h a

private theorem castRelativeCycle_value (P : Pair.{w}) {p q : ℕ} (h : p = q)
    (a : (RComplex P).cycles (p : ℤ)) :
    relativeCocycleValue F₂ P q (castRelativeCycle P h a) =
      cast (congrArg (Cochain F₂ P.space) h) (relativeCocycleValue F₂ P p a) := by
  subst q
  rfl

private theorem castRelativeCycle_class (P : Pair.{w}) {p q : ℕ} (h : p = q)
    (a : (RComplex P).cycles (p : ℤ)) :
    (RComplex P).homologyπ (q : ℤ) (castRelativeCycle P h a) =
      regrade (fun k => HCR F₂ P k) h ((RComplex P).homologyπ (p : ℤ) a) := by
  subst q
  rfl

private theorem regrade_zero (V : ℤ → ModuleCat.{w} F₂) {p q : ℕ} (h : p = q) :
    regrade (fun k => (V k : Type w)) h 0 = 0 := by
  subst q
  rfl

/-- A lift of the squared cocycle is the cup-i primitive of the square of
the coboundary of a lift. This computes the two connecting classes. -/
theorem connectingCompatibility : Expected.connectingCompatibility.{w} := by
  intro D A R U hD _ laws P h n j a
  by_cases hj : j ≤ n+1
  · have hs : Function.Surjective ((AComplex P.sub).homologyπ (n : ℤ)) :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨x, hx⟩ := (h (n : ℤ)).surjective_g ((AComplex P.sub).iCycles (n : ℤ) a)
    let c := ordinaryCochainsEquiv F₂ F₂ P.space n x
    have hc : restrictCochain P.inclusion n c = cocycleValue F₂ P.sub n a :=
      (restriction_coordinates P n x).symm.trans
        (congrArg (ordinaryCochainsEquiv F₂ F₂ P.sub n) hx)
    obtain ⟨b, hconn, hb⟩ := connecting_representative P h n a c hc
    obtain ⟨a', ha', haClass⟩ := laws.absolute_represents P.sub n j a
    obtain ⟨b', hb', hbClass⟩ := laws.relative_represents P (n+1) j b
    let c' := Squares.squarePrimitive D (n := n) (m := n+j) (i := (n+1)-j) (by omega) c
    have hd : restrictCochain P.inclusion (n+1) (delta F₂ P.space n c) = 0 := by
      rw [← hb]
      exact P202.RelativeCupProduct.relativeValue_vanishes F₂ P (n+1)
        ((RComplex P).iCycles ((n+1 : ℕ) : ℤ) b)
    have hc' : restrictCochain P.inclusion (n+j) c' = cocycleValue F₂ P.sub (n+j) a' := by
      exact (primitive_restrict D hD P.inclusion rfl _ c hd).trans
        ((congrArg (squareCochain D P.sub n j) hc).trans ha'.symm)
    obtain ⟨v, hvClass, hv⟩ := connecting_representative P h (n+j) a' c' hc'
    let e : (n+j)+1 = (n+1)+j := by omega
    have ev : b' = castRelativeCycle P e v := by
      apply relativeCocycleValue_injective P h ((n+1)+j)
      rw [castRelativeCycle_value, hv, hb', hb]
      change squareCochain D P.space (n+1) j (delta F₂ P.space n c) =
        cast (congrArg (Cochain F₂ P.space) e) (delta F₂ P.space (n+j) c')
      rw [show delta F₂ P.space (n+j) c' = _ from delta_primitive D hD P.space hj e c]
      exact (cast_cast (congrArg (Cochain F₂ P.space) e.symm)
        (congrArg (Cochain F₂ P.space) e) _).symm
    rw [hconn, hbClass, haClass, hvClass, ev, castRelativeCycle_class]
  · rw [laws.relative_unstable P (n+1) j (by omega),
      laws.absolute_unstable P.sub n j (by omega)]
    simp only [LinearMap.zero_apply, map_zero]
    exact (regrade_zero (fun k => HCR F₂ P k) _).symm

/-- The degree-zero case of external Cartan. -/
theorem external_degree_zero {D : ∀ i, Operation.{w} i}
    {A : AbsoluteFamily.{w}} {R : RelativeFamily.{w}} {U : ReducedFamily.{w}}
    (laws : Laws D A R U) (X Y : TopCat.{w}) (p q : ℕ)
    (a : HC F₂ X p) (b : HC F₂ Y q) :
    A (productSpace X Y) (p+q) 0 (cohomologyCross F₂ X Y p q a b) =
      Finset.sum (Finset.antidiagonal 0).attach (fun i : CartanIndex 0 =>
        regrade (fun n => (HC F₂ (productSpace X Y) n : Type w)) (cartanDegree p q 0 i)
          (cohomologyCross F₂ X Y (p+i.val.1) (q+i.val.2)
            (A X p i.val.1 a) (A Y q i.val.2 b))) := by
  let i : CartanIndex 0 := ⟨(0, 0), Finset.mem_antidiagonal.mpr rfl⟩
  rw [Finset.sum_eq_single i]
  · change A (productSpace X Y) (p+q) 0 (cohomologyCross F₂ X Y p q a b) =
      regrade (fun n => (HC F₂ (productSpace X Y) n : Type w)) (show (p+q)+0 = (p+q)+0 from rfl)
        (cohomologyCross F₂ X Y p q (A X p 0 a) (A Y q 0 b))
    rw [laws.absolute_zero, laws.absolute_zero, laws.absolute_zero]
    rfl
  · intro q _ h
    exfalso
    apply h
    apply Subtype.ext
    have hq := Finset.mem_antidiagonal.mp q.property
    change q.val = (0, 0)
    exact Prod.ext (by simp; omega) (by simp; omega)
  · exact fun h => (h (Finset.mem_attach _ _)).elim

/-- External Cartan in indices above the degree of the external product. -/
theorem external_above_degree {D : ∀ i, Operation.{w} i}
    {A : AbsoluteFamily.{w}} {R : RelativeFamily.{w}} {U : ReducedFamily.{w}}
    (laws : Laws D A R U) (X Y : TopCat.{w}) (p q j : ℕ) (hj : p+q < j)
    (a : HC F₂ X p) (b : HC F₂ Y q) :
    A (productSpace X Y) (p+q) j (cohomologyCross F₂ X Y p q a b) =
      Finset.sum (Finset.antidiagonal j).attach (fun i : CartanIndex j =>
        regrade (fun n => (HC F₂ (productSpace X Y) n : Type w)) (cartanDegree p q j i)
          (cohomologyCross F₂ X Y (p+i.val.1) (q+i.val.2)
            (A X p i.val.1 a) (A Y q i.val.2 b))) := by
  rw [laws.absolute_unstable (productSpace X Y) (p+q) j hj, LinearMap.zero_apply]
  symm
  apply Finset.sum_eq_zero
  intro i _
  have hi := Finset.mem_antidiagonal.mp i.property
  by_cases hp : p < i.val.1
  · rw [laws.absolute_unstable X p i.val.1 hp, LinearMap.zero_apply]
    simp only [cohomologyCross, map_zero, LinearMap.zero_apply]
    exact regrade_zero (HC F₂ (productSpace X Y)) _
  · have hq : q < i.val.2 := by omega
    rw [laws.absolute_unstable Y q i.val.2 hq, LinearMap.zero_apply]
    simp only [cohomologyCross, map_zero]
    exact regrade_zero (HC F₂ (productSpace X Y)) _

private theorem of_regrade (X : TopCat.{w}) {p q : ℕ} (h : p = q) (x : HC F₂ X p) :
    DirectSum.of (P202Specs.CupProduct.H F₂ X) q (regrade (fun k => HC F₂ X k) h x) =
      DirectSum.of (P202Specs.CupProduct.H F₂ X) p x := by
  subst q
  rfl

private theorem cross_square (X Y : TopCat.{w}) (p q : ℕ)
    (a : HC F₂ X p) (b : HC F₂ Y q) :
    cup F₂ (productSpace X Y) (p+q) (p+q)
        (cohomologyCross F₂ X Y p q a b) (cohomologyCross F₂ X Y p q a b) =
      regrade (fun k => HC F₂ (productSpace X Y) k)
        (show (p+p)+(q+q) = (p+q)+(p+q) by omega)
        (cohomologyCross F₂ X Y (p+p) (q+q) (cup F₂ X p p a a) (cup F₂ Y q q b b)) := by
  let Z := productSpace X Y
  let V := P202Specs.CupProduct.H F₂ Z
  let r := (P202.CupProduct.naturalCupRing F₂ P202.EilenbergZilber.equivalence).ring Z
  let : DirectSum.GRing V := r.gradedRing
  let ι := DirectSum.of V
  let a' := hPullback F₂ (firstProjection X Y) p a
  let b' := hPullback F₂ (secondProjection X Y) q b
  let u := ι p a'
  let v := ι q b'
  have hm (s t : ℕ) (c : HC F₂ Z s) (d : HC F₂ Z t) :
      ι s c * ι t d = ι (s+t) (cup F₂ Z s t c d) :=
    (DirectSum.of_mul_of (A := V) (i := s) (j := t) c d).trans (congrArg (ι (s+t)) (r.product_eq s t c d))
  have hcomm : v*u = u*v := by
    have sign (c : HC F₂ Z ((p+q : ℕ) : ℤ)) : (-1 : ℤ)^(q*p) • c = c := by
      have e : (-1 : F₂) = 1 := ZMod.neg_eq_self_mod_two 1
      rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg, Int.cast_one, e, one_pow, one_smul]
    have h := r.graded_commutative q p b' a'
    rw [sign] at h
    exact (hm q p b' a').trans ((DirectSum.of_eq_of_gradedMonoid_eq h).trans (hm p q a' b').symm)
  let cross := cohomologyCross F₂ X Y p q a b
  have hcross : ι (p+q) cross = u*v := (hm p q a' b').symm
  have hX : hPullback F₂ (firstProjection X Y) (p+p) (cup F₂ X p p a a) =
      cup F₂ Z p p a' a' :=
    P202.CupProduct.represented_product_natural F₂ (P202.CupProduct.hCup F₂)
      (P202.CupProduct.hCup_represents F₂) (firstProjection X Y) p p a a
  have hY : hPullback F₂ (secondProjection X Y) (q+q) (cup F₂ Y q q b b) =
      cup F₂ Z q q b' b' :=
    P202.CupProduct.represented_product_natural F₂ (P202.CupProduct.hCup F₂)
      (P202.CupProduct.hCup_represents F₂) (secondProjection X Y) q q b b
  have hh : ι ((p+p)+(q+q))
      (cohomologyCross F₂ X Y (p+p) (q+q) (cup F₂ X p p a a) (cup F₂ Y q q b b)) =
      (u*u)*(v*v) := by
    unfold cohomologyCross
    rw [hX, hY, ← hm, ← hm, ← hm]
  apply DirectSum.of_injective (β := V) ((p+q)+(p+q))
  rw [of_regrade]
  change ι ((p+q)+(p+q)) (cup F₂ Z (p+q) (p+q) cross cross) = _
  rw [← hm, hcross, hh]
  calc
    (u*v)*(u*v) = u*((v*u)*v) := by simp only [mul_assoc]
    _ = (u*u)*(v*v) := by rw [hcomm]; simp only [mul_assoc]

/-- External Cartan at the top index, using the graded commutativity of cup. -/
theorem external_top_degree {D : ∀ i, Operation.{w} i}
    {A : AbsoluteFamily.{w}} {R : RelativeFamily.{w}} {U : ReducedFamily.{w}}
    (laws : Laws D A R U) (X Y : TopCat.{w}) (p q : ℕ)
    (a : HC F₂ X p) (b : HC F₂ Y q) :
    A (productSpace X Y) (p+q) (p+q) (cohomologyCross F₂ X Y p q a b) =
      Finset.sum (Finset.antidiagonal (p+q)).attach (fun i : CartanIndex (p+q) =>
        regrade (fun n => (HC F₂ (productSpace X Y) n : Type w)) (cartanDegree p q (p+q) i)
          (cohomologyCross F₂ X Y (p+i.val.1) (q+i.val.2)
            (A X p i.val.1 a) (A Y q i.val.2 b))) := by
  let i : CartanIndex (p+q) := ⟨(p,q), Finset.mem_antidiagonal.mpr rfl⟩
  rw [Finset.sum_eq_single i, laws.absolute_top]
  · change _ = regrade (fun n => (HC F₂ (productSpace X Y) n : Type w)) (cartanDegree p q (p+q) i)
      (cohomologyCross F₂ X Y (p+p) (q+q) (A X p p a) (A Y q q b))
    rw [laws.absolute_top, laws.absolute_top]
    exact cross_square X Y p q a b
  · intro k _ hk
    have hs := Finset.mem_antidiagonal.mp k.property
    by_cases hp : p < k.val.1
    · rw [laws.absolute_unstable X p k.val.1 hp, LinearMap.zero_apply]
      simp only [cohomologyCross, map_zero, LinearMap.zero_apply]
      exact regrade_zero (HC F₂ (productSpace X Y)) _
    · have hq : q < k.val.2 := by
        by_contra hq
        apply hk
        apply Subtype.ext
        change k.val = (p,q)
        exact Prod.ext (by simp; omega) (by simp; omega)
      rw [laws.absolute_unstable Y q k.val.2 hq, LinearMap.zero_apply]
      simp only [cohomologyCross, map_zero]
      exact regrade_zero (HC F₂ (productSpace X Y)) _
  · exact fun h => (h (Finset.mem_attach _ _)).elim

section CochainCartan

open P202Specs.CohomologyPairs (ordinaryCochainFunctor)
open P202Specs.CupProduct (castCochain)

def exteriorCochain (X Y : TopCat.{w}) (p q : ℕ)
    (a : Cochain F₂ X p) (b : Cochain F₂ Y q) : Cochain F₂ (productSpace X Y) (p+q) :=
  cochainCup F₂ (productSpace X Y) p q
    (restrictCochain (firstProjection X Y) p a)
    (restrictCochain (secondProjection X Y) q b)

/-- The exterior cochain is evaluation on the corresponding AW component. -/
theorem exteriorCochain_aw (X Y : TopCat.{w}) (p q : ℕ)
    (a : Cochain F₂ X p) (b : Cochain F₂ Y q) :
    exteriorCochain X Y p q a b =
      (P202Specs.CupProduct.tensorPairing F₂ a b).comp
        ((LinearMap.proj (R := F₂)
          (φ := fun i : P202Specs.AlexanderWhitney.Diagonal (p+q) =>
            P202Specs.AlexanderWhitney.Summand F₂ X Y i.val.1 i.val.2)
          ⟨(p,q),rfl⟩).comp (alexanderWhitney F₂ X Y (p+q))) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ F₂
    (P202Specs.SingularChains.Chains F₂ (productSpace X Y) (p+q))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne]
  change P202Specs.CupProduct.cup F₂ (productSpace X Y) p q
      (restrictCochain (firstProjection X Y) p a) (restrictCochain (secondProjection X Y) q b)
      (Finsupp.single s 1) =
    P202Specs.CupProduct.tensorPairing F₂ a b
      (P202Specs.AlexanderWhitney.aw F₂ X Y (p+q) (Finsupp.single s 1) ⟨(p,q),rfl⟩)
  rw [P202.CupProduct.cup_single, P202.AlexanderWhitney.formula, one_smul, one_mul]
  unfold P202Specs.AlexanderWhitney.awComponent
  rw [P202.CupProduct.tensorPairing_tmul]
  change a (((P202Specs.SingularChains.chainMap F₂ F₂ (firstProjection X Y)).f p).hom _) *
      b (((P202Specs.SingularChains.chainMap F₂ F₂ (secondProjection X Y)).f q).hom _) = _
  rw [P202.SingularChains.chainMap_single, P202.SingularChains.chainMap_single]
  congr 3

private theorem exterior_represents (X Y : TopCat.{w}) (p q : ℕ)
    (a : (AComplex X).cycles (p : ℤ)) (b : (AComplex Y).cycles (q : ℤ)) :
    ∃ c : (AComplex (productSpace X Y)).cycles ((p+q : ℕ) : ℤ),
      cocycleValue F₂ (productSpace X Y) (p+q) c =
        exteriorCochain X Y p q (cocycleValue F₂ X p a) (cocycleValue F₂ Y q b) ∧
      (AComplex (productSpace X Y)).homologyπ ((p+q : ℕ) : ℤ) c =
        cohomologyCross F₂ X Y p q ((AComplex X).homologyπ (p : ℤ) a)
          ((AComplex Y).homologyπ (q : ℤ) b) := by
  let f := firstProjection X Y
  let g := secondProjection X Y
  let a' := cyclesMap ((ordinaryCochainFunctor F₂ F₂).map f.op) (p : ℤ) a
  let b' := cyclesMap ((ordinaryCochainFunctor F₂ F₂).map g.op) (q : ℤ) b
  obtain ⟨c, hc, he⟩ := P202.CupProduct.hCup_represents F₂ (productSpace X Y) p q a' b'
  refine ⟨c, ?_, ?_⟩
  · rw [hc]
    exact congrArg₂ (fun u v => cochainCup F₂ (productSpace X Y) p q u v)
      (P202.CupProduct.cocycleValue_pullback F₂ f p a)
      (P202.CupProduct.cocycleValue_pullback F₂ g q b)
  · unfold cohomologyCross
    erw [P202.CupProduct.hPullback_homologyπ F₂ f p a, P202.CupProduct.hPullback_homologyπ F₂ g q b]
    exact he.symm

private def castAbsoluteCycle (X : TopCat.{w}) {p q : ℕ} (h : p = q)
    (a : (AComplex X).cycles (p : ℤ)) : (AComplex X).cycles (q : ℤ) :=
  regrade (fun k => (AComplex X).cycles k) h a

private theorem castAbsoluteCycle_value (X : TopCat.{w}) {p q : ℕ} (h : p = q)
    (a : (AComplex X).cycles (p : ℤ)) :
    cocycleValue F₂ X q (castAbsoluteCycle X h a) =
      castCochain F₂ h (cocycleValue F₂ X p a) := by
  subst q
  rfl

private theorem castAbsoluteCycle_class (X : TopCat.{w}) {p q : ℕ} (h : p = q)
    (a : (AComplex X).cycles (p : ℤ)) :
    (AComplex X).homologyπ (q : ℤ) (castAbsoluteCycle X h a) =
      regrade (fun k => HC F₂ X k) h ((AComplex X).homologyπ (p : ℤ) a) := by
  subst q
  rfl

/-- The cochain difference required for Cartan to descend to cohomology. -/
def externalCochainDifference (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (p q j : ℕ) (a : Cochain F₂ X p) (b : Cochain F₂ Y q) :
    Cochain F₂ (productSpace X Y) ((p+q)+j) :=
  squareCochain D (productSpace X Y) (p+q) j (exteriorCochain X Y p q a b) -
    Finset.sum (Finset.antidiagonal j).attach (fun i : CartanIndex j =>
      castCochain F₂ (cartanDegree p q j i)
        (exteriorCochain X Y (p+i.val.1) (q+i.val.2)
          (squareCochain D X p i.val.1 a) (squareCochain D Y q i.val.2 b)))

/-- The cochain comparison implies Cartan for the precise descended operations
and exterior product. It suffices to compare in indices strictly between zero
and the degree of the external product. -/
theorem external_of_cochain_comparison {D : ∀ i, Operation.{w} i}
    {A : AbsoluteFamily.{w}} {R : RelativeFamily.{w}} {U : ReducedFamily.{w}}
    (laws : Laws D A R U)
    (h : ∀ (X Y : TopCat.{w}) (p q j : ℕ) (_ : 0 < j) (_ : j < p+q)
      (a : (AComplex X).cycles (p : ℤ)) (b : (AComplex Y).cycles (q : ℤ)),
      ∃ c : Cochain F₂ (productSpace X Y) (p+q+j-1),
        castCochain F₂ (show p+q+j = (p+q+j-1)+1 by omega)
            (externalCochainDifference D X Y p q j (cocycleValue F₂ X p a) (cocycleValue F₂ Y q b)) =
          delta F₂ (productSpace X Y) (p+q+j-1) c) :
    External A := by
  intro X Y p q j a b
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact external_degree_zero laws X Y p q a b
  rcases lt_trichotomy j (p+q) with hj' | rfl | hj'
  · let Z := productSpace X Y
    let m := p+q+j
    obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective ((AComplex X).homologyπ (p : ℤ))).mp
      inferInstance a
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective ((AComplex Y).homologyπ (q : ℤ))).mp
      inferInstance b
    obtain ⟨ab, hab, habClass⟩ := exterior_represents X Y p q a b
    obtain ⟨z, hz, hzClass⟩ := laws.absolute_represents Z (p+q) j ab
    have reps (i : CartanIndex j) :
        ∃ zᵢ : (AComplex Z).cycles (m : ℤ),
          cocycleValue F₂ Z m zᵢ =
            castCochain F₂ (cartanDegree p q j i)
              (exteriorCochain X Y (p+i.val.1) (q+i.val.2)
                (squareCochain D X p i.val.1 (cocycleValue F₂ X p a))
                (squareCochain D Y q i.val.2 (cocycleValue F₂ Y q b))) ∧
          (AComplex Z).homologyπ (m : ℤ) zᵢ =
            regrade (fun k => HC F₂ Z k) (cartanDegree p q j i)
              (cohomologyCross F₂ X Y (p+i.val.1) (q+i.val.2)
                (A X p i.val.1 ((AComplex X).homologyπ (p : ℤ) a))
                (A Y q i.val.2 ((AComplex Y).homologyπ (q : ℤ) b))) := by
      obtain ⟨a', ha', haClass⟩ := laws.absolute_represents X p i.val.1 a
      obtain ⟨b', hb', hbClass⟩ := laws.absolute_represents Y q i.val.2 b
      obtain ⟨v, hv, hvClass⟩ := exterior_represents X Y (p+i.val.1) (q+i.val.2) a' b'
      refine ⟨castAbsoluteCycle Z (cartanDegree p q j i) v, ?_, ?_⟩
      · rw [castAbsoluteCycle_value, hv, ha', hb']
      · rw [castAbsoluteCycle_class, hvClass, haClass, hbClass]
    choose t ht htClass using reps
    let w : (AComplex Z).cycles (m : ℤ) := Finset.sum (Finset.antidiagonal j).attach t
    have hw : cocycleValue F₂ Z m (z - w) =
        externalCochainDifference D X Y p q j (cocycleValue F₂ X p a) (cocycleValue F₂ Y q b) := by
      change P202.CupProduct.cocycleValueLinear F₂ Z m (z - w) = _
      rw [map_sub]
      change cocycleValue F₂ Z m z - P202.CupProduct.cocycleValueLinear F₂ Z m (Finset.sum _ t) = _
      rw [hz, hab, map_sum]
      unfold externalCochainDifference
      congr 1
      exact Finset.sum_congr rfl fun i _ => ht i
    obtain ⟨c, hc⟩ := h X Y p q j hj hj' a b
    have hzero := P202.CupProduct.homologyπ_eq_zero_of_delta F₂ Z m (m-1) (z-w)
      (show m = (m-1)+1 by dsimp [m]; omega) c
      ((congrArg (castCochain F₂ _) hw).trans hc)
    change _ = _
    erw [← habClass, hzClass]
    rw [map_sub, sub_eq_zero] at hzero
    refine hzero.trans ?_
    change (AComplex Z).homologyπ (m : ℤ) (Finset.sum _ t) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => htClass i
  · exact external_top_degree laws X Y p q a b
  · exact external_above_degree laws X Y p q j hj' a b

end CochainCartan

section ProductDiagonal

open scoped TensorProduct
open P202Specs.SingularChains (Chains)
open P202Specs.CupProduct (tensorPairing)
open P202Specs.AlexanderWhitney (Summand)
open JointGeometry.HigherDiagonals.Specs (singular inclusion projection IsAlexanderWhitney)
open JointGeometry.Cartan.FourTensor.Specs
  (FourSplit FourTensor chainD singularTensorInclusion singularHigherDiagonal awAt
    productDiagonalComponent twistedDiagonalAt tensorResolutionComponent chainRegrade
    diagonalViaProduct diagonalViaResolution resolutionComponent fourTensorBoundary fourTensorSwap)

/-- The cochain operation is evaluation of the transported higher diagonal.
This also applies when the two cochains have different degrees. -/
theorem singularCupI_evaluation (D : ∀ i, Operation.{w} i)
    {X : TopCat.{w}} {p q m i : ℕ} (h : p+q = m+i)
    (a : Cochain F₂ X p) (b : Cochain F₂ X q) (x : Chains F₂ X m) :
    Squares.singularCupI D h a b x =
      tensorPairing F₂ a b (singularHigherDiagonal D X m i x ⟨(p,q),h⟩) := by
  let z := D i (singular X) m ((projection (singular X)).f m x) ⟨(p,q),h⟩
  let f := ((inclusion (singular X)).f p).hom
  let g := ((inclusion (singular X)).f q).hom
  change ((LinearMap.mul' F₂ F₂).comp (TensorProduct.map (a.comp f) (b.comp g))) z =
    tensorPairing F₂ a b (TensorProduct.map f g z)
  induction z using TensorProduct.inductionOn with
  | tmul u v => exact (P202.CupProduct.tensorPairing_tmul F₂ a b (f u) (g v)).symm
  | add u v hu hv => simp only [map_add, hu, hv]

private theorem modTwoTensorSign {M : Type*} [AddCommGroup M] [Module F₂ M] (n : ℕ) (x : M) :
    (-1 : ℤ)^n • x = x := by
  have e : (-1 : F₂) = 1 := ZMod.neg_eq_self_mod_two 1
  rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg, Int.cast_one, e, one_pow, one_smul]


def tensorEvaluation {M N : Type w} [AddCommGroup M] [Module F₂ M]
    [AddCommGroup N] [Module F₂ N] (f : M →ₗ[F₂] F₂) (g : N →ₗ[F₂] F₂) :
    M ⊗[F₂] N →ₗ[F₂] F₂ :=
  (LinearMap.mul' F₂ F₂).comp (TensorProduct.map f g)

@[simp] private theorem tensorEvaluation_tmul {M N : Type w} [AddCommGroup M] [Module F₂ M]
    [AddCommGroup N] [Module F₂ N] (f : M →ₗ[F₂] F₂) (g : N →ₗ[F₂] F₂) (x : M) (y : N) :
    tensorEvaluation f g (x ⊗ₜ[F₂] y) = f x * g y := by
  simp [tensorEvaluation]

private theorem tensorEvaluation_regroup {M N P Q : Type w}
    [AddCommGroup M] [Module F₂ M] [AddCommGroup N] [Module F₂ N]
    [AddCommGroup P] [Module F₂ P] [AddCommGroup Q] [Module F₂ Q]
    (a : M →ₗ[F₂] F₂) (b : N →ₗ[F₂] F₂) (c : P →ₗ[F₂] F₂) (d : Q →ₗ[F₂] F₂)
    (z : (M ⊗[F₂] N) ⊗[F₂] (P ⊗[F₂] Q)) :
    tensorEvaluation (tensorEvaluation a c) (tensorEvaluation b d)
      (TensorProduct.tensorTensorTensorComm F₂ M N P Q z) =
      tensorEvaluation (tensorEvaluation a b) (tensorEvaluation c d) z := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v =>
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' => simp only [TensorProduct.add_tmul, map_add, hu, hu']
    | tmul x y =>
      induction v using TensorProduct.inductionOn with
      | add v v' hv hv' => simp only [TensorProduct.tmul_add, map_add, hv, hv']
      | tmul s t => simp only [TensorProduct.tensorTensorTensorComm_tmul, tensorEvaluation_tmul]
                    ac_rfl

private theorem tensorEvaluation_map {M N P Q : Type w}
    [AddCommGroup M] [Module F₂ M] [AddCommGroup N] [Module F₂ N]
    [AddCommGroup P] [Module F₂ P] [AddCommGroup Q] [Module F₂ Q]
    (a : P →ₗ[F₂] F₂) (b : Q →ₗ[F₂] F₂)
    (f : M →ₗ[F₂] P) (g : N →ₗ[F₂] Q) (z : M ⊗[F₂] N) :
    tensorEvaluation a b (TensorProduct.map f g z) =
      tensorEvaluation (a.comp f) (b.comp g) z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp
  | add u v hu hv => simp only [map_add, hu, hv]

theorem productDiagonalComponent_evaluation (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (m i p q : ℕ) (h : (p+q)+(p+q) = m+i)
    (a : Cochain F₂ X p) (b : Cochain F₂ Y q) (x : Chains F₂ (productSpace X Y) m) :
    tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
        (productDiagonalComponent D X Y m i p p q q h x) =
      Squares.singularCupI D h (exteriorCochain X Y p q a b) (exteriorCochain X Y p q a b) x := by
  let w := singularHigherDiagonal D (productSpace X Y) m i x ⟨(p+q,p+q),h⟩
  have hc : (tensorPairing F₂ a b).comp (awAt X Y p q) = exteriorCochain X Y p q a b :=
    (exteriorCochain_aw X Y p q a b).symm
  rw [singularCupI_evaluation]
  change tensorEvaluation (tensorEvaluation a a) (tensorEvaluation b b)
      (TensorProduct.tensorTensorTensorComm F₂ _ _ _ _
        (TensorProduct.map (awAt X Y p q) (awAt X Y p q) w)) =
    tensorEvaluation (exteriorCochain X Y p q a b) (exteriorCochain X Y p q a b) w
  rw [tensorEvaluation_regroup, tensorEvaluation_map]
  change tensorEvaluation ((tensorPairing F₂ a b).comp (awAt X Y p q))
    ((tensorPairing F₂ a b).comp (awAt X Y p q)) w = _
  rw [hc]

private theorem twistedDiagonalAt_evaluation (D : ∀ i, Operation.{w} i) (X : TopCat.{w})
    (n i p : ℕ) (h : p+p = n+i) (t : Bool) (a : Cochain F₂ X p) :
    (tensorPairing F₂ a a).comp (twistedDiagonalAt D X n i p p h t) = Squares.singularCupI D h a a := by
  apply LinearMap.ext
  intro x
  rw [singularCupI_evaluation]
  cases t
  · rfl
  · let z := singularHigherDiagonal D X n i x ⟨(p,p),h⟩
    change tensorPairing F₂ a a ((-1 : ℤ)^(p*p) • TensorProduct.comm F₂ _ _ z) =
      tensorPairing F₂ a a z
    rw [modTwoTensorSign]
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]

theorem tensorResolutionComponent_evaluation (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (p q r s a b : ℕ) (hX : a+a = p+r) (hY : b+b = q+s)
    (u : Cochain F₂ X a) (v : Cochain F₂ Y b) (x : Chains F₂ (productSpace X Y) (p+q)) :
    tensorEvaluation (tensorPairing F₂ u u) (tensorPairing F₂ v v)
        (tensorResolutionComponent D X Y p q r s a a b b hX hY x) =
      exteriorCochain X Y p q (Squares.singularCupI D hX u u) (Squares.singularCupI D hY v v) x := by
  unfold tensorResolutionComponent
  rw [LinearMap.comp_apply, tensorEvaluation_map]
  rw [twistedDiagonalAt_evaluation, twistedDiagonalAt_evaluation, exteriorCochain_aw]
  rfl

/-- Evaluation against a tensor of two double cocycles kills the diagonal norm. -/
theorem fourTensorSwap_evaluation (X Y : TopCat.{w}) (p q n : ℕ) (h : (p+p)+(q+q) = n)
    (a : Cochain F₂ X p) (b : Cochain F₂ Y q) (z : FourTensor X Y n) :
    tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
        (fourTensorSwap X Y n z ⟨p,p,q,q,h⟩) =
      tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b) (z ⟨p,p,q,q,h⟩) := by
  have hs (W : TopCat.{w}) (p : ℕ) (c : Cochain F₂ W p) :
      (tensorPairing F₂ c c).comp (TensorProduct.comm F₂ (Chains F₂ W p) (Chains F₂ W p)).toLinearMap =
        tensorPairing F₂ c c := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  change tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
    (TensorProduct.map (TensorProduct.comm F₂ (Chains F₂ X p) (Chains F₂ X p)).toLinearMap
      (TensorProduct.comm F₂ (Chains F₂ Y q) (Chains F₂ Y q)).toLinearMap (z ⟨p,p,q,q,h⟩)) = _
  rw [tensorEvaluation_map, hs, hs]

private theorem tensorEvaluation_rTensor_zero {M N P : Type w}
    [AddCommGroup M] [Module F₂ M] [AddCommGroup N] [Module F₂ N]
    [AddCommGroup P] [Module F₂ P] (f : M →ₗ[F₂] P)
    (a : P →ₗ[F₂] F₂) (b : N →ₗ[F₂] F₂) (ha : ∀ u, a (f u) = 0)
    (z : M ⊗[F₂] N) : tensorEvaluation a b (f.rTensor N z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => rw [LinearMap.rTensor_tmul, tensorEvaluation_tmul, ha, zero_mul]
  | add u v hu hv => simp only [map_add, hu, hv, add_zero]

private theorem tensorEvaluation_lTensor_zero {M N P : Type w}
    [AddCommGroup M] [Module F₂ M] [AddCommGroup N] [Module F₂ N]
    [AddCommGroup P] [Module F₂ P] (f : N →ₗ[F₂] P)
    (a : M →ₗ[F₂] F₂) (b : P →ₗ[F₂] F₂) (hb : ∀ v, b (f v) = 0)
    (z : M ⊗[F₂] N) : tensorEvaluation a b (f.lTensor M z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => rw [LinearMap.lTensor_tmul, tensorEvaluation_tmul, hb, mul_zero]
  | add u v hu hv => simp only [map_add, hu, hv, add_zero]

/-- Evaluation against two double cocycles annihilates the total boundary. -/
theorem fourTensorBoundary_evaluation (X Y : TopCat.{w}) (p q n : ℕ) (h : (p+p)+(q+q) = n)
    (a : Cochain F₂ X p) (b : Cochain F₂ Y q) (ha : delta F₂ X p a = 0) (hb : delta F₂ Y q b = 0)
    (z : FourTensor X Y (n+1)) :
    tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
        (fourTensorBoundary X Y n z ⟨p,p,q,q,h⟩) = 0 := by
  let ev := tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
  change ev (((P202Specs.AlexanderWhitney.leftBoundary F₂ X X p p).rTensor
        (Summand F₂ Y Y q q)) (z ⟨p+1,p,q,q,by omega⟩) +
      ((P202Specs.AlexanderWhitney.rightBoundary F₂ X X p p).rTensor
        (Summand F₂ Y Y q q)) (z ⟨p,p+1,q,q,by omega⟩) +
      ((P202Specs.AlexanderWhitney.leftBoundary F₂ Y Y q q).lTensor
        (Summand F₂ X X p p)) (z ⟨p,p,q+1,q,by omega⟩) +
      ((P202Specs.AlexanderWhitney.rightBoundary F₂ Y Y q q).lTensor
        (Summand F₂ X X p p)) (z ⟨p,p,q,q+1,by omega⟩)) = _
  simp only [ev, map_add,
    tensorEvaluation_rTensor_zero _ _ _ (P202.CupProduct.tensorPairing_leftBoundary F₂ a a ha),
    tensorEvaluation_rTensor_zero _ _ _ (P202.CupProduct.tensorPairing_rightBoundary F₂ a a ha),
    tensorEvaluation_lTensor_zero _ _ _ (P202.CupProduct.tensorPairing_leftBoundary F₂ b b hb),
    tensorEvaluation_lTensor_zero _ _ _ (P202.CupProduct.tensorPairing_rightBoundary F₂ b b hb),
    add_zero]

/-- Evaluation of the equivariant homotopy equation leaves only the
coboundary of the evaluation of the homotopy in the previous source degree. -/
theorem productDiagonal_homotopy_evaluation (D : ∀ i, Operation.{w} i)
    (X Y : TopCat.{w}) (m i p q : ℕ) (h : (p+p)+(q+q) = m+1+i)
    (a : Cochain F₂ X p) (b : Cochain F₂ Y q) (ha : delta F₂ X p a = 0) (hb : delta F₂ Y q b = 0)
    (H : Chains F₂ (productSpace X Y) (m+1) →ₗ[F₂] FourTensor X Y (m+1+i+1))
    (Hprev : Chains F₂ (productSpace X Y) m →ₗ[F₂] FourTensor X Y (m+1+i))
    (K : Chains F₂ (productSpace X Y) (m+1) →ₗ[F₂] FourTensor X Y (m+1+i))
    (hh : ∀ x, diagonalViaProduct D X Y (m+1) i x - diagonalViaResolution D X Y (m+1) i x =
      fourTensorBoundary X Y (m+1+i) (H x) +
        Hprev (P202Specs.SingularChains.boundary F₂ F₂ (productSpace X Y) m x) +
        (K x + fourTensorSwap X Y (m+1+i) (K x))) :
    ∃ c : Cochain F₂ (productSpace X Y) m, ∀ x,
      tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
          ((diagonalViaProduct D X Y (m+1) i x - diagonalViaResolution D X Y (m+1) i x)
            ⟨p,p,q,q,h⟩) =
        delta F₂ (productSpace X Y) m c x := by
  let k : FourSplit (m+1+i) := ⟨p,p,q,q,h⟩
  let ev := tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
  refine ⟨ev.comp ((LinearMap.proj (R := F₂)
    (φ := fun j : FourSplit (m+1+i) =>
      Summand F₂ X X j.x₁ j.x₂ ⊗[F₂] Summand F₂ Y Y j.y₁ j.y₂) k).comp Hprev), ?_⟩
  intro x
  rw [hh]
  simp only [k, Pi.add_apply, map_add, ev, fourTensorBoundary_evaluation X Y p q _ h a b ha hb,
    fourTensorSwap_evaluation X Y p q _ h a b, ZModModule.add_self, zero_add, add_zero]
  rfl

section ResolutionEvaluation

open P202Specs.CupProduct (castCochain)
open private operation_above from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_HigherDiagonals

private theorem cupI_above (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {X : TopCat.{w}} {p q m i : ℕ} (h : p+q = m+i) (hi : m < i)
    (a : Cochain F₂ X p) (b : Cochain F₂ X q) :
    Squares.singularCupI D h a b = 0 := by
  apply LinearMap.ext
  intro x
  rw [singularCupI_evaluation]
  unfold singularHigherDiagonal
  simp [operation_above i (D i) (hD.1 i) _ m hi]

private theorem castCochain_chainRegrade (X : TopCat.{w}) {m n : ℕ} (h : n = m)
    (v : Cochain F₂ X n) (x : Chains F₂ X m) :
    castCochain F₂ h v x = v (chainRegrade X h.symm x) := by
  subst m
  rfl

private theorem castCochain_eq_cast (X : TopCat.{w}) {m n : ℕ} (e : m = n)
    (a : Cochain F₂ X m) :
    castCochain F₂ e a = cast (congrArg (Cochain F₂ X) e) a := by
  subst n
  rfl

private theorem filterAntidiagonal_complement {M : Type*} [AddCommMonoid M]
    (p q j : ℕ) (hj : j ≤ p+q)
    (f : CartanIndex (p+q-j) → M) (g : CartanIndex j → M)
    (h : ∀ (v : CartanIndex (p+q-j)) (hv : v.val.1 ≤ p ∧ v.val.2 ≤ q),
      f v = g ⟨(p-v.val.1,q-v.val.2), Finset.mem_antidiagonal.mpr (by
        have := Finset.mem_antidiagonal.mp v.property
        omega)⟩) :
    ∑ v ∈ (Finset.antidiagonal (p+q-j)).attach.filter (fun v => v.val.1 ≤ p ∧ v.val.2 ≤ q), f v =
      ∑ v ∈ (Finset.antidiagonal j).attach.filter (fun v => v.val.1 ≤ p ∧ v.val.2 ≤ q), g v := by
  let u (k l : ℕ) (hkl : k+l = p+q)
      (v : CartanIndex k) (hv : v.val.1 ≤ p ∧ v.val.2 ≤ q) : CartanIndex l :=
    ⟨(p-v.val.1,q-v.val.2), Finset.mem_antidiagonal.mpr (by
      have := Finset.mem_antidiagonal.mp v.property
      omega)⟩
  have hk : (p+q-j)+j = p+q := by omega
  have hl : j+(p+q-j) = p+q := by omega
  refine Finset.sum_bij' (fun v hv => u _ _ hk v (Finset.mem_filter.mp hv).2)
    (fun v hv => u _ _ hl v (Finset.mem_filter.mp hv).2) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Nat.sub_le .., Nat.sub_le ..⟩
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Nat.sub_le .., Nat.sub_le ..⟩
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    apply Subtype.ext
    exact Prod.ext (by change p-(p-v.val.1) = v.val.1; omega)
      (by change q-(q-v.val.2) = v.val.2; omega)
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    apply Subtype.ext
    exact Prod.ext (by change p-(p-v.val.1) = v.val.1; omega)
      (by change q-(q-v.val.2) = v.val.2; omega)
  · intro v hv
    exact h v (Finset.mem_filter.mp hv).2

private theorem squareCochain_as_cupI (D : ∀ i, Operation.{w} i) (X : TopCat.{w})
    (p j r : ℕ) (hj : j ≤ p) (hr : r = p-j) (h : p+p = (p+j)+r) (a : Cochain F₂ X p) :
    squareCochain D X p j a = Squares.singularCupI D h a a := by
  subst r
  rw [squareCochain, dite_eq_left hj]
  rfl

set_option maxHeartbeats 1000000 in
theorem diagonalViaResolution_evaluation (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X Y : TopCat.{w}) (p q j : ℕ) (hj : j ≤ p+q)
    (a : Cochain F₂ X p) (b : Cochain F₂ Y q) (x : Chains F₂ (productSpace X Y) (p+q+j)) :
    tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
      (diagonalViaResolution D X Y (p+q+j) (p+q-j) x
        ⟨p,p,q,q,by omega⟩) =
      (Finset.sum (Finset.antidiagonal j).attach (fun v : CartanIndex j =>
        castCochain F₂ (cartanDegree p q j v)
          (exteriorCochain X Y (p+v.val.1) (q+v.val.2)
            (squareCochain D X p v.val.1 a) (squareCochain D Y q v.val.2 b)))) x := by
  let Z := productSpace X Y
  let m := p+q+j
  let i := p+q-j
  let k : FourSplit (m+i) := ⟨p,p,q,q,by dsimp [m,i]; omega⟩
  let ev := tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
  let f := fun v : CartanIndex i => ev (resolutionComponent D X Y m i k v x)
  let g := fun v : CartanIndex j => castCochain F₂ (cartanDegree p q j v)
    (exteriorCochain X Y (p+v.val.1) (q+v.val.2)
      (squareCochain D X p v.val.1 a) (squareCochain D Y q v.val.2 b)) x
  change ev ((Finset.sum (Finset.antidiagonal i).attach (resolutionComponent D X Y m i k)) x) = _
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  change (∑ v ∈ (Finset.antidiagonal i).attach, f v) = ∑ v ∈ (Finset.antidiagonal j).attach, g v
  have hzR (v : CartanIndex i) (hv : ¬ (v.val.1 ≤ p ∧ v.val.2 ≤ q)) : f v = 0 := by
    dsimp only [f, resolutionComponent, k, FourSplit.x₁, FourSplit.x₂, FourSplit.y₁, FourSplit.y₂]
    split
    next hr =>
      split
      next hs =>
        rw [LinearMap.comp_apply, tensorResolutionComponent_evaluation]
        rcases not_and_or.mp hv with h | h
        · rw [cupI_above D hD (i := v.val.1) (m := p+p-v.val.1) _ (by omega)]
          simp [exteriorCochain, restrictCochain]
        · rw [cupI_above D hD (i := v.val.2) (m := q+q-v.val.2) _ (by omega)]
          simp [exteriorCochain, restrictCochain]
      next => simp
    next => simp
  have hzS (v : CartanIndex j) (hv : ¬ (v.val.1 ≤ p ∧ v.val.2 ≤ q)) : g v = 0 := by
    have hs {n₁ n₂ : ℕ} (h : n₁ = n₂) : castCochain F₂ h (0 : Cochain F₂ Z n₁) = 0 := by
      subst n₂
      rfl
    dsimp only [g]
    rcases not_and_or.mp hv with h | h
    · have hz : squareCochain D X p v.val.1 a = 0 := by simp [squareCochain, h]
      rw [hz]
      simp [exteriorCochain, restrictCochain, hs]
    · have hz : squareCochain D Y q v.val.2 b = 0 := by simp [squareCochain, h]
      rw [hz]
      simp [exteriorCochain, restrictCochain, hs]
  rw [← Finset.sum_filter_of_ne (fun v _ => not_imp_comm.mp (hzR v)),
      ← Finset.sum_filter_of_ne (fun v _ => not_imp_comm.mp (hzS v))]
  apply filterAntidiagonal_complement p q j hj f g
  intro v hv
  dsimp only [f, g, resolutionComponent, k, FourSplit.x₁, FourSplit.x₂, FourSplit.y₁, FourSplit.y₂]
  rw [dite_eq_left (by omega : v.val.1 ≤ p+p), dite_eq_left (by omega : v.val.2 ≤ q+q),
    LinearMap.comp_apply, tensorResolutionComponent_evaluation]
  have hp : p+p-v.val.1 = p+(p-v.val.1) := by omega
  have hq : q+q-v.val.2 = q+(q-v.val.2) := by omega
  let u := p+p-v.val.1
  let w := q+q-v.val.2
  let j₁ := p-v.val.1
  let j₂ := q-v.val.2
  have hsum : (u+w) = m := by
    have hvsum := Finset.mem_antidiagonal.mp v.property
    dsimp [u,w,m,i] at *
    omega
  let a₀ := Squares.singularCupI D (X := X) (p := p) (q := p) (m := u) (i := v.val.1)
    (by dsimp [u]; omega) a a
  let b₀ := Squares.singularCupI D (X := Y) (p := q) (q := q) (m := w) (i := v.val.2)
    (by dsimp [w]; omega) b b
  have ha' : castCochain F₂ hp a₀ = squareCochain D X p j₁ a := by
    rw [squareCochain_as_cupI D X p j₁ v.val.1 (by dsimp [j₁]; omega)
      (by dsimp [j₁]; omega) (by dsimp [j₁]; omega)]
    rw [castCochain_eq_cast]
    exact cast_singularCupI D (m := u) (m' := p+j₁) (i := v.val.1) hp
      (by dsimp [u]; omega) (by dsimp [j₁]; omega) a a
  have hb' : castCochain F₂ hq b₀ = squareCochain D Y q j₂ b := by
    rw [squareCochain_as_cupI D Y q j₂ v.val.2 (by dsimp [j₂]; omega)
      (by dsimp [j₂]; omega) (by dsimp [j₂]; omega)]
    rw [castCochain_eq_cast]
    exact cast_singularCupI D (m := w) (m' := q+j₂) (i := v.val.2) hq
      (by dsimp [w]; omega) (by dsimp [j₂]; omega) b b
  have hext {a₁ a₂ b₁ b₂ t : ℕ} (e₁ : a₁ = a₂) (e₂ : b₁ = b₂)
      (e₃ : a₁+b₁ = t) (e₄ : a₂+b₂ = t) (f₁ : Cochain F₂ X a₁) (f₂ : Cochain F₂ Y b₁) :
      castCochain F₂ e₃ (exteriorCochain X Y a₁ b₁ f₁ f₂) =
        castCochain F₂ e₄
          (exteriorCochain X Y a₂ b₂ (castCochain F₂ e₁ f₁) (castCochain F₂ e₂ f₂)) := by
    subst a₂
    subst b₂
    rfl
  change exteriorCochain X Y u w a₀ b₀ (chainRegrade Z hsum.symm x) =
    castCochain F₂ _ (exteriorCochain X Y (p+j₁) (q+j₂)
      (squareCochain D X p j₁ a) (squareCochain D Y q j₂ b)) x
  rw [← castCochain_chainRegrade Z hsum, hext hp hq hsum _, ha', hb']

private theorem evaluated_product_difference (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X Y : TopCat.{w}) (p q j : ℕ) (hj : j ≤ p+q)
    (a : Cochain F₂ X p) (b : Cochain F₂ Y q) (x : Chains F₂ (productSpace X Y) (p+q+j)) :
    tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
        ((diagonalViaProduct D X Y (p+q+j) (p+q-j) x -
          diagonalViaResolution D X Y (p+q+j) (p+q-j) x) ⟨p,p,q,q,by omega⟩) =
      externalCochainDifference D X Y p q j a b x := by
  let Z := productSpace X Y
  let h : (p+q)+(p+q) = (p+q+j)+(p+q-j) := by omega
  change tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
    (productDiagonalComponent D X Y (p+q+j) (p+q-j) p p q q h x -
      diagonalViaResolution D X Y (p+q+j) (p+q-j) x ⟨p,p,q,q,by omega⟩) = _
  rw [map_sub, productDiagonalComponent_evaluation, diagonalViaResolution_evaluation D hD X Y p q j hj]
  unfold externalCochainDifference
  rw [LinearMap.sub_apply, squareCochain_as_cupI D Z _ _ _ hj rfl h]

private theorem evaluated_difference_transport (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X Y : TopCat.{w}) (p q j m : ℕ) (hj : j ≤ p+q) (hm : p+q+j = m)
    (a : Cochain F₂ X p) (b : Cochain F₂ Y q) (x : Chains F₂ (productSpace X Y) m) :
    tensorEvaluation (tensorPairing F₂ a a) (tensorPairing F₂ b b)
        ((diagonalViaProduct D X Y m (p+q-j) x - diagonalViaResolution D X Y m (p+q-j) x)
          ⟨p,p,q,q,by omega⟩) =
      castCochain F₂ hm (externalCochainDifference D X Y p q j a b) x := by
  subst m
  exact evaluated_product_difference D hD X Y p q j hj a b x

/-- Local generator equations sufficient for cochain descent. The equivariant
comparison gives the three maps in this equation from its homotopy components. -/
def ProductDiagonalComparison (D : ∀ i, Operation.{w} i) : Prop :=
  ∀ (X Y : TopCat.{w}) (m i : ℕ),
    ∃ (H : Chains F₂ (productSpace X Y) (m+1) →ₗ[F₂] FourTensor X Y (m+1+i+1))
      (Hprev : Chains F₂ (productSpace X Y) m →ₗ[F₂] FourTensor X Y (m+1+i))
      (K : Chains F₂ (productSpace X Y) (m+1) →ₗ[F₂] FourTensor X Y (m+1+i)),
      ∀ x, diagonalViaProduct D X Y (m+1) i x - diagonalViaResolution D X Y (m+1) i x =
        fourTensorBoundary X Y (m+1+i) (H x) +
          Hprev (P202Specs.SingularChains.boundary F₂ F₂ (productSpace X Y) m x) +
          (K x + fourTensorSwap X Y (m+1+i) (K x))

open JointGeometry.Cartan.FourTensor.Specs (Family differential norm)

/-- Evaluate the inherited linear-map homotopy equation on ordinary chains. -/
private theorem product_diagonal_comparison (D : ∀ i, Operation.{w} i)
    (hD : Coherent D) (hAW : IsAlexanderWhitney (D 0)) : ProductDiagonalComparison D := by
  let F (i : ℕ) : Family.{w} i := fun X Y n => diagonalViaProduct D X Y n i
  let G (i : ℕ) : Family.{w} i := fun X Y n => diagonalViaResolution D X Y n i
  obtain ⟨H, hH⟩ := AcyclicModels.comparison F G
    (ProductDiagonal.diagonalViaProduct_equivariant D hD)
    (ResolutionDiagonal.equivariant D hD) (ProductDiagonal.diagonalViaProduct_vertex D hAW)
  intro X Y m i
  let sourceTerm (i : ℕ) : Chains F₂ (productSpace X Y) m →ₗ[F₂] FourTensor X Y (m+1+i) :=
    cast (congrArg (fun k => Chains F₂ (productSpace X Y) m →ₗ[F₂] FourTensor X Y k)
      (show m+(i+1) = m+1+i by omega)) (H i X Y m)
  have sub_eq_add (i : ℕ) (u v : FourTensor X Y (m+1+i)) : u - v = u + v := by
    funext k
    change u k - v k = u k + v k
    rw [sub_eq_add_neg, ZModModule.neg_eq_self]
  cases i with
  | zero =>
    refine ⟨H 0 X Y (m+1), sourceTerm 0, 0, ?_⟩
    intro x
    have he := LinearMap.congr_fun (hH.2.1 X Y (m+1)) x
    change fourTensorBoundary X Y (m+1) (H 0 X Y (m+1) x) +
        sourceTerm 0 (chainD (productSpace X Y) m x) =
      diagonalViaProduct D X Y (m+1) 0 x + diagonalViaResolution D X Y (m+1) 0 x at he
    refine (sub_eq_add 0 _ _).trans ?_
    simp only [LinearMap.zero_apply, map_zero, add_zero]
    exact he.symm
  | succ i =>
    refine ⟨H (i+1) X Y (m+1), sourceTerm (i+1), H i X Y (m+1), ?_⟩
    intro x
    have he := LinearMap.congr_fun (hH.2.2 i X Y (m+1)) x
    change (differential (H (i+1)) X Y (m+1) x) + norm (H i) X Y (m+1) x = _ at he
    change (fourTensorBoundary X Y (m+1+(i+1)) (H (i+1) X Y (m+1) x) +
        sourceTerm (i+1) (chainD (productSpace X Y) m x)) +
      (H i X Y (m+1) x + fourTensorSwap X Y (m+1+(i+1)) (H i X Y (m+1) x)) =
        diagonalViaProduct D X Y (m+1) (i+1) x +
          diagonalViaResolution D X Y (m+1) (i+1) x at he
    exact (sub_eq_add (i+1) _ _).trans he.symm

private theorem externalCochainDifference_boundary (D : ∀ i, Operation.{w} i)
    (hD : Coherent D) (hcomp : ProductDiagonalComparison D)
    (X Y : TopCat.{w}) (p q j m : ℕ) (hj : j ≤ p+q) (hm : p+q+j = m+1)
    (a : Cochain F₂ X p) (b : Cochain F₂ Y q)
    (ha : delta F₂ X p a = 0) (hb : delta F₂ Y q b = 0) :
    ∃ c : Cochain F₂ (productSpace X Y) m,
      castCochain F₂ hm (externalCochainDifference D X Y p q j a b) =
        delta F₂ (productSpace X Y) m c := by
  let i := p+q-j
  have hi : (p+p)+(q+q) = m+1+i := by dsimp [i]; omega
  obtain ⟨H, Hprev, K, hh⟩ := hcomp X Y m i
  obtain ⟨c, hc⟩ := productDiagonal_homotopy_evaluation D X Y m i p q hi a b ha hb H Hprev K hh
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro x
  exact (evaluated_difference_transport D hD X Y p q j (m+1) hj hm a b x).symm.trans (hc x)

theorem externalCartan : Expected.externalCartan.{w} := by
  intro D A R U hD hAW laws
  have hcomp := product_diagonal_comparison D hD hAW
  apply external_of_cochain_comparison (D := D) (A := A) (R := R) (U := U) laws
  intro X Y p q j hj hj' a b
  exact externalCochainDifference_boundary D hD hcomp X Y p q j (p+q+j-1)
    (by omega) (by omega) (cocycleValue F₂ X p a) (cocycleValue F₂ Y q b)
    (P202.CupProduct.cocycleValue_delta F₂ X p a)
    (P202.CupProduct.cocycleValue_delta F₂ Y q b)

theorem internalCartan : Expected.internalCartan.{w} := by
  intro D A R U hD hAW laws
  exact internal_of_external laws (externalCartan D A R U hD hAW laws)

end ResolutionEvaluation

end ProductDiagonal

section Reduced

open JointGeometry.SpaceCofibers.Specs (reducedPairSequence)
open JointGeometry.SpaceCofibers.Specs.Foundations (reducedPairProjection reducedPairCohomologyMap)
open P202Specs.SingularChains (reducedFunctor ordinaryFunctor reducedNonnegativeIso ordinaryNonnegativeIso)
open P202Specs.RelativeSingularChains (projection inclusion relativeMap)
open P202Specs.CohomologyPairs (dualComplexFunctor relativeCochainFunctor)
open P202Specs.ChainLES (connecting)
open P202.AlexanderDuality (ordinaryToReducedCochains forgetAugmentation)

private abbrev absComparison (X : TopCat.{w}) (k : ℤ) :=
  homologyMap (ordinaryToReducedCochains F₂ X) k

private def relComparison (P : Pair.{w}) (k : ℤ) :
    HCR F₂ P k ≅ reducedHCR F₂ P k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso
    ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).mapIso
      (P202.MayerVietoris.reducedOrdinaryRelativeIso F₂ P).op)

private theorem homologyMap_class {K L : CochainComplex (ModuleCat.{w} F₂) ℤ}
    (f : K ⟶ L) (k : ℤ) (a : K.cycles k) :
    homologyMap f k (K.homologyπ k a) = L.homologyπ k (cyclesMap f k a) :=
  congrArg (fun g : K.cycles k ⟶ L.homology k => g a) (homologyπ_naturality f k)

private theorem cyclesMap_value {K L : CochainComplex (ModuleCat.{w} F₂) ℤ}
    (f : K ⟶ L) (k : ℤ) (a : K.cycles k) :
    L.iCycles k (cyclesMap f k a) = f.f k (K.iCycles k a) :=
  congrArg (fun g : K.cycles k ⟶ L.X k => g a) (cyclesMap_i f k)

private theorem absComparison_value (X : TopCat.{w}) (n : ℕ) (a : (AComplex X).cycles (n : ℤ)) :
    reducedCocycleValue X n (cyclesMap (ordinaryToReducedCochains F₂ X) (n : ℤ) a) =
      cocycleValue F₂ X n a := by
  unfold reducedCocycleValue cocycleValue
  let f : AComplex X ⟶ UComplex X := ordinaryToReducedCochains F₂ X
  have hf : (UComplex X).iCycles (n : ℤ) (cyclesMap f (n : ℤ) a) =
      f.f (n : ℤ) ((AComplex X).iCycles (n : ℤ) a) := cyclesMap_value f _ _
  change ((UComplex X).iCycles (n : ℤ) (cyclesMap f (n : ℤ) a)).comp
    ((reducedNonnegativeIso F₂ F₂ X n).inv.hom) = _
  rw [hf]
  apply LinearMap.ext
  intro c
  change (show _ →ₗ[F₂] F₂ from (AComplex X).iCycles (n : ℤ) a)
    ((ordinaryNonnegativeIso F₂ F₂ X n).inv
      ((reducedNonnegativeIso F₂ F₂ X n).hom ((reducedNonnegativeIso F₂ F₂ X n).inv c))) = _
  rw [show (reducedNonnegativeIso F₂ F₂ X n).hom ((reducedNonnegativeIso F₂ F₂ X n).inv c) = c
    from (reducedNonnegativeIso F₂ F₂ X n).toLinearEquiv.apply_symm_apply c]
  rfl

private theorem reducedValue_injective (X : TopCat.{w}) (n : ℕ) :
    Function.Injective (reducedCocycleValue X n) := by
  intro a b h
  apply (ModuleCat.mono_iff_injective ((UComplex X).iCycles (n : ℤ))).mp inferInstance
  apply LinearMap.ext
  intro c
  obtain ⟨d, rfl⟩ := (reducedNonnegativeIso F₂ F₂ X n).symm.toLinearEquiv.surjective c
  exact LinearMap.congr_fun h d

private theorem absComparison_surjective (X : TopCat.{w}) (n : ℕ) :
    Function.Surjective (absComparison X (n : ℤ)) := by
  let f : AComplex X ⟶ UComplex X := ordinaryToReducedCochains F₂ X
  have : IsIso (f.f (n : ℤ)) := P202.AlexanderDuality.ordinaryToReducedCochains_isIso_f F₂ X n
  have : IsIso (f.f ((n+1 : ℕ) : ℤ)) :=
    P202.AlexanderDuality.ordinaryToReducedCochains_isIso_f F₂ X (n+1)
  intro b
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective ((UComplex X).homologyπ (n : ℤ))).mp
    inferInstance b
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (f.f (n : ℤ))).mp inferInstance
    ((UComplex X).iCycles (n : ℤ) a)
  have hd : (AComplex X).d (n : ℤ) ((n+1 : ℕ) : ℤ) x = 0 := by
    apply (ModuleCat.mono_iff_injective (f.f ((n+1 : ℕ) : ℤ))).mp inferInstance
    rw [map_zero]
    have e := congrArg (fun g : (AComplex X).X (n : ℤ) ⟶ (UComplex X).X ((n+1 : ℕ) : ℤ) => g x)
      (f.comm (n : ℤ) ((n+1 : ℕ) : ℤ))
    change (UComplex X).d (n : ℤ) ((n+1 : ℕ) : ℤ) (f.f (n : ℤ) x) =
      f.f ((n+1 : ℕ) : ℤ) ((AComplex X).d (n : ℤ) ((n+1 : ℕ) : ℤ) x) at e
    rw [← e, hx]
    exact congrArg (fun g : (UComplex X).cycles (n : ℤ) ⟶ (UComplex X).X ((n+1 : ℕ) : ℤ) => g a)
      ((UComplex X).iCycles_d _ _)
  let a' := cycleOfElement F₂ (AComplex X) n x hd
  refine ⟨(AComplex X).homologyπ (n : ℤ) a', (homologyMap_class f _ _).trans ?_⟩
  congr 1
  apply (ModuleCat.mono_iff_injective ((UComplex X).iCycles (n : ℤ))).mp inferInstance
  rw [cyclesMap_value f (n : ℤ) a', iCycles_cycleOfElement, hx]

private theorem absComparison_square {D : ∀ i, Operation.{w} i}
    {A : AbsoluteFamily.{w}} {R : RelativeFamily.{w}} {U : ReducedFamily.{w}}
    (laws : Laws D A R U) (X : TopCat.{w}) (n j : ℕ) (a : HC F₂ X n) :
    U X n j (absComparison X (n : ℤ) a) =
      absComparison X ((n+j : ℕ) : ℤ) (A X n j a) := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective ((AComplex X).homologyπ (n : ℤ))).mp
    inferInstance a
  let f : AComplex X ⟶ UComplex X := ordinaryToReducedCochains F₂ X
  obtain ⟨b, hb, hclass⟩ := laws.absolute_represents X n j a
  obtain ⟨e, he, ec⟩ := laws.reduced_represents X n j (cyclesMap f (n : ℤ) a)
  change U X n j (homologyMap f (n : ℤ) ((AComplex X).homologyπ (n : ℤ) a)) =
    homologyMap f ((n+j : ℕ) : ℤ) (A X n j ((AComplex X).homologyπ (n : ℤ) a))
  rw [homologyMap_class, hclass, homologyMap_class, ec]
  congr 1
  apply reducedValue_injective
  exact he.trans ((congrArg (squareCochain D X n j) (absComparison_value X n a)).trans
    (hb.symm.trans (absComparison_value X (n+j) b).symm))

private def cochainComparison (P : Pair.{w}) :
    cochainSequence F₂ F₂ P ⟶ reducedPairSequence F₂ P := by
  let F := dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)
  let α := F.map (P202.MayerVietoris.reducedOrdinaryRelativeIso F₂ P).hom.op
  let e := forgetAugmentation F₂
  let β : AComplex P.space ⟶ UComplex P.space := ordinaryToReducedCochains F₂ P.space
  let γ : AComplex P.sub ⟶ UComplex P.sub := ordinaryToReducedCochains F₂ P.sub
  refine ShortComplex.Hom.mk α β γ ?_ ?_
  · change α ≫ P202.AlexanderDuality.reducedRelativeToAbsolute F₂ P =
      relativeToAbsolute F₂ F₂ P ≫ β
    exact P202.AlexanderDuality.reducedCochainProjection_square F₂ P
  · change F.map (e P.space).op ≫ F.map (inclusion (reducedFunctor F₂ F₂) P).op =
      F.map (inclusion (ordinaryFunctor F₂ F₂) P).op ≫ F.map (e P.sub).op
    have hchain : inclusion (reducedFunctor F₂ F₂) P ≫ e P.space =
        e P.sub ≫ inclusion (ordinaryFunctor F₂ F₂) P :=
      P202.AlexanderDuality.forgetAugmentation_naturality F₂ P.inclusion
    have hc := congrArg (fun g => F.map g.op) hchain
    rw [op_comp, op_comp, F.map_comp, F.map_comp] at hc
    exact hc

private abbrev ordExact (P : Pair.{w}) : DegreewiseShortExact (cochainSequence F₂ F₂ P) :=
  P202.CohomologyPairs.short_exact F₂ F₂ P

private theorem comparison_boundary (P : Pair.{w})
    (h : DegreewiseShortExact (reducedPairSequence F₂ P)) (k : ℤ) :
    PairConnecting F₂ P (ordExact P) k ≫ (relComparison P (k+1)).hom =
      absComparison P.sub k ≫ connecting h k (k+1) (by simp) :=
  (P202.ChainLES.naturality (cochainComparison P) (ordExact P) h).2.2 k (k+1) (by simp)

private theorem comparison_projection (P : Pair.{w})
    (h : DegreewiseShortExact (reducedPairSequence F₂ P)) (k : ℤ) :
    (relComparison P k).hom ≫ reducedPairProjection F₂ P k =
      homologyMap (relativeToAbsolute F₂ F₂ P) k ≫ absComparison P.space k :=
  ((P202.ChainLES.naturality (cochainComparison P) (ordExact P) h).1 k).symm

private theorem comparison_natural {P Q : Pair.{w}} (f : P ⟶ Q) (k : ℤ) :
    (relComparison Q k).hom ≫ reducedPairCohomologyMap F₂ f k =
      (JointGeometry.Homology.Specs.relativeCohomologyFunctor F₂ k).map f.op ≫
        (relComparison P k).hom := by
  let F := dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)
  let e := P202.MayerVietoris.reducedOrdinaryRelativeNatIso.{0,w} F₂
  change homologyMap (F.map (e.hom.app Q).op) k ≫
      homologyMap (F.map (relativeMap (reducedFunctor F₂ F₂) f).op) k =
    homologyMap (F.map (relativeMap (ordinaryFunctor F₂ F₂) f).op) k ≫
      homologyMap (F.map (e.hom.app P).op) k
  have hn : relativeMap (reducedFunctor F₂ F₂) f ≫ e.hom.app Q =
      e.hom.app P ≫ relativeMap (ordinaryFunctor F₂ F₂) f := e.hom.naturality f
  have h := congrArg (fun g => homologyMap (F.map g.op) k) hn
  rw [op_comp, op_comp, F.map_comp, F.map_comp, homologyMap_comp, homologyMap_comp] at h
  exact h

private def reducedRelSquare (R : RelativeFamily.{w}) (P : Pair.{w}) (n j : ℕ)
    (a : reducedHCR F₂ P n) : reducedHCR F₂ P ((n+j : ℕ) : ℤ) :=
  (relComparison P ((n+j : ℕ) : ℤ)).hom (R P n j ((relComparison P n).inv a))

private theorem reducedRelSquare_rep (R : RelativeFamily.{w}) (P : Pair.{w}) (n j : ℕ)
    (a : HCR F₂ P n) :
    reducedRelSquare R P n j ((relComparison P n).hom a) =
      (relComparison P ((n+j : ℕ) : ℤ)).hom (R P n j a) := by
  unfold reducedRelSquare
  rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]
  rfl

private theorem reducedRelSquare_natural {D : ∀ i, Operation.{w} i}
    {A : AbsoluteFamily.{w}} {R : RelativeFamily.{w}} {U : ReducedFamily.{w}}
    (laws : Laws D A R U) {P Q : Pair.{w}} (f : P ⟶ Q) (n j : ℕ) (x : reducedHCR F₂ Q n) :
    reducedRelSquare R P n j (reducedPairCohomologyMap F₂ f n x) =
      reducedPairCohomologyMap F₂ f (n+j : ℕ) (reducedRelSquare R Q n j x) := by
  let a := (relComparison Q n).inv x
  have ha : (relComparison Q n).hom a = x := by
    change ((relComparison Q n).inv ≫ (relComparison Q n).hom) x = x
    rw [Iso.inv_hom_id]
    rfl
  rw [← ha, reducedRelSquare_rep]
  have e (k : ℤ) (u : HCR F₂ Q k) :
      reducedPairCohomologyMap F₂ f k ((relComparison Q k).hom u) =
        (relComparison P k).hom ((JointGeometry.Homology.Specs.relativeCohomologyFunctor F₂ k).map f.op u) :=
    congrArg (fun g : HCR F₂ Q k ⟶ reducedHCR F₂ P k => g u) (comparison_natural f k)
  rw [e, e, reducedRelSquare_rep, laws.relative_natural]

private theorem relativeToAbsolute_square {D : ∀ i, Operation.{w} i}
    {A : AbsoluteFamily.{w}} {R : RelativeFamily.{w}} {U : ReducedFamily.{w}}
    (laws : Laws D A R U) (P : Pair.{w}) (n j : ℕ) (x : HCR F₂ P n) :
    A P.space n j (homologyMap (relativeToAbsolute F₂ F₂ P) (n : ℤ) x) =
      homologyMap (relativeToAbsolute F₂ F₂ P) ((n+j : ℕ) : ℤ) (R P n j x) := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective ((RComplex P).homologyπ (n : ℤ))).mp
    inferInstance x
  let f := relativeToAbsolute F₂ F₂ P
  have eq (k : ℕ) (z : (RComplex P).cycles (k : ℤ)) :
      cocycleValue F₂ P.space k (cyclesMap f (k : ℤ) z) = relativeCocycleValue F₂ P k z := by
    unfold cocycleValue relativeCocycleValue
    rw [cyclesMap_value]
  obtain ⟨b, hb, hbc⟩ := laws.relative_represents P n j a
  obtain ⟨c, hc, hcc⟩ := laws.absolute_represents P.space n j (cyclesMap f (n : ℤ) a)
  change A P.space n j (homologyMap f (n : ℤ) ((RComplex P).homologyπ (n : ℤ) a)) =
    homologyMap f ((n+j : ℕ) : ℤ) (R P n j ((RComplex P).homologyπ (n : ℤ) a))
  rw [homologyMap_class, hcc, hbc, homologyMap_class]
  congr 1
  apply P202.CupProduct.cocycleValue_injective F₂ P.space (n+j)
  rw [hc, eq, eq, hb]

private theorem reducedProjection_square {D : ∀ i, Operation.{w} i}
    {A : AbsoluteFamily.{w}} {R : RelativeFamily.{w}} {U : ReducedFamily.{w}}
    (laws : Laws D A R U) (P : Pair.{w})
    (h : DegreewiseShortExact (reducedPairSequence F₂ P)) (n j : ℕ) (x : reducedHCR F₂ P n) :
    U P.space n j (reducedPairProjection F₂ P n x) =
      reducedPairProjection F₂ P (n+j : ℕ) (reducedRelSquare R P n j x) := by
  let a := (relComparison P n).inv x
  have ha : (relComparison P n).hom a = x := by
    change ((relComparison P n).inv ≫ (relComparison P n).hom) x = x
    rw [Iso.inv_hom_id]
    rfl
  rw [← ha, reducedRelSquare_rep]
  have e (k : ℤ) (u : HCR F₂ P k) :
      reducedPairProjection F₂ P k ((relComparison P k).hom u) =
        absComparison P.space k (homologyMap (relativeToAbsolute F₂ F₂ P) k u) :=
    congrArg (fun g : HCR F₂ P k ⟶ reducedHC F₂ P.space k => g u) (comparison_projection P h k)
  rw [e, e, absComparison_square laws, relativeToAbsolute_square laws]

private theorem regrade_morphism (V W : ℤ → ModuleCat.{w} F₂) (f : ∀ k, V k ⟶ W k)
    {p q : ℕ} (h : p = q) (x : V p) :
    f q (regrade (fun k => (V k : Type w)) h x) =
      regrade (fun k => (W k : Type w)) h (f p x) := by
  subst q
  rfl

private theorem reducedConnecting_square {D : ∀ i, Operation.{w} i}
    {A : AbsoluteFamily.{w}} {R : RelativeFamily.{w}} {U : ReducedFamily.{w}}
    (laws : Laws D A R U) (hconn : Connecting A R) (P : Pair.{w})
    (h : DegreewiseShortExact (reducedPairSequence F₂ P)) (n j : ℕ) (x : reducedHC F₂ P.sub n) :
    reducedRelSquare R P (n+1) j (connecting h (n : ℤ) (n+1) (by simp) x) =
      regrade (fun k => reducedHCR F₂ P k) (show (n+j)+1 = (n+1)+j by omega)
        (connecting h ((n+j : ℕ) : ℤ) ((n+j : ℕ) + 1) (by simp) (U P.sub n j x)) := by
  obtain ⟨a, rfl⟩ := absComparison_surjective P.sub n x
  have e (k : ℕ) (u : HC F₂ P.sub k) :
      connecting h (k : ℤ) (k+1) (by simp) (absComparison P.sub (k : ℤ) u) =
        (relComparison P ((k : ℤ)+1)).hom (PairConnecting F₂ P (ordExact P) k u) :=
    congrArg (fun g : HC F₂ P.sub k ⟶ reducedHCR F₂ P ((k : ℤ)+1) => g u)
      (comparison_boundary P h k).symm
  rw [e]
  change reducedRelSquare R P (n+1) j
      ((relComparison P ((n+1 : ℕ) : ℤ)).hom (PairConnecting F₂ P (ordExact P) n a)) = _
  rw [reducedRelSquare_rep, absComparison_square laws, e]
  refine (congrArg (fun u => (relComparison P (((n+1)+j : ℕ) : ℤ)).hom u)
    (hconn P (ordExact P) n j a)).trans ?_
  exact regrade_morphism (HCR F₂ P) (reducedHCR F₂ P) (fun k => (relComparison P k).hom) _ _

open JointGeometry.Spectra.Specs (BasedCW BasedSpace suspension)
open JointGeometry.SpaceCofibers.ConeGeometry
open JointGeometry.SpaceCofibers (basedCellular reducedQuotientComparison_projection)
open P202Specs.GoodPairQuotient (quotientPair quotientPairMap quotientProjection)
open private coneSuspension coneSuspension_natural suspensionComparison baseComparison pairExact pairBoundary
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConnectingComparison
open private reducedPairProjection_natural reducedPairProjectionIso
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

local instance (X : BasedCW.{w}) : T2Space X.toBasedSpace := X.hausdorff
local instance (X : BasedCW.{w}) : T1Space (basedCellular X).toBasedSpace :=
  inferInstanceAs (T1Space X.toBasedSpace)

private def coneQuotientPairMap (X : BasedSpace.{w}) :
    quotientPair (conePair X) ⟶ pointPair (suspension X) :=
  ⟨(TopCat.isoOfHomeo (coneQuotientHomeomorph X)).hom, by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact Spectra.Specs.suspMk_eq_point (Or.inr (Or.inl rfl))⟩

private theorem suspensionComparison_projection (X : BasedCW.{w}) (k : ℤ) :
    reducedPairProjection F₂ (pointPair (suspension X.toBasedSpace)) k ≫
        (suspensionComparison F₂ (basedCellular X) k).hom =
      reducedPairCohomologyMap F₂ (coneToSuspensionPair X.toBasedSpace) k := by
  let Y := X.toBasedSpace
  let g := coneQuotientPairMap Y
  let d := coneGoodPair (basedCellular X)
  let F := reducedCohomologyFunctor F₂ k
  change reducedPairProjection F₂ (pointPair (suspension Y)) k ≫
      (F.map g.map.op ≫ (SpaceCofibers.reducedQuotientComparison F₂ d k).hom) = _
  rw [← Category.assoc, reducedPairProjection_natural, Category.assoc]
  erw [reducedQuotientComparison_projection F₂ d k]
  let G := reducedRelativeCohomologyFunctor F₂ k
  change G.map g.op ≫ G.map (quotientPairMap (conePair Y)).op =
    G.map (coneToSuspensionPair Y).op
  have hg : quotientPairMap (conePair Y) ≫ g = coneToSuspensionPair Y := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    rfl
  rw [← G.map_comp, ← op_comp, hg]

private theorem pointPairProjection_iso (X : BasedSpace.{w}) (k : ℤ) :
    IsIso (reducedPairProjection F₂ (pointPair X) k) := by
  let P := pointPair X
  have : Nonempty P.sub := ⟨⟨X.point, rfl⟩⟩
  have : Subsingleton P.sub :=
    ⟨fun x y => Subtype.ext ((show x.val = X.point from x.property).trans
      (show y.val = X.point from y.property).symm)⟩
  exact reducedPairProjectionIso F₂ P (P202.PrismHomotopy.contractible F₂ F₂ P.sub) k

private theorem suspensionComparison_square {D : ∀ i, Operation.{w} i}
    {A : AbsoluteFamily.{w}} {R : RelativeFamily.{w}} {U : ReducedFamily.{w}}
    (laws : Laws D A R U) (X : BasedCW.{w}) (n j : ℕ)
    (a : reducedHC F₂ (suspension X.toBasedSpace).space n) :
    (suspensionComparison F₂ (basedCellular X) (n+j : ℕ)).hom
        (U (suspension X.toBasedSpace).space n j a) =
      reducedRelSquare R (conePair X.toBasedSpace) n j
        ((suspensionComparison F₂ (basedCellular X) n).hom a) := by
  let Y := X.toBasedSpace
  let S := suspension Y
  let P := pointPair S
  let g := coneToSuspensionPair Y
  have : IsIso (reducedPairProjection F₂ P n) := pointPairProjection_iso S n
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (reducedPairProjection F₂ P n)).mp inferInstance a
  have e (k : ℤ) (z : reducedHCR F₂ P k) :
      (suspensionComparison F₂ (basedCellular X) k).hom (reducedPairProjection F₂ P k z) =
        reducedPairCohomologyMap F₂ g k z :=
    congrArg (fun m : reducedHCR F₂ P k ⟶ reducedHCR F₂ (conePair Y) k => m z)
      (suspensionComparison_projection X k)
  change (suspensionComparison F₂ (basedCellular X) (n+j : ℕ)).hom
      (U P.space n j (reducedPairProjection F₂ P n a)) =
    reducedRelSquare R (conePair Y) n j
      ((suspensionComparison F₂ (basedCellular X) n).hom (reducedPairProjection F₂ P n a))
  rw [reducedProjection_square laws P (pairExact F₂ P), e, e, reducedRelSquare_natural laws]

private theorem coneSuspension_boundary (X : BasedCW.{w}) (k : ℤ)
    (h : DegreewiseShortExact (reducedPairSequence F₂ (conePair X.toBasedSpace))) :
    (reducedCohomologyFunctor F₂ k).map (coneBaseMap X.toBasedSpace).op ≫
      (coneSuspension F₂ (basedCellular X) k).hom ≫
        (suspensionComparison F₂ (basedCellular X) (k+1)).hom =
      connecting h k (k+1) (by simp) := by
  let Y := X.toBasedSpace
  change (baseComparison F₂ Y k).hom ≫
      (coneSuspension F₂ (basedCellular X) k).hom ≫
        (suspensionComparison F₂ (basedCellular X) (k+1)).hom = _
  change (baseComparison F₂ Y k).hom ≫
      ((baseComparison F₂ Y k).inv ≫ pairBoundary F₂ (conePair Y) k ≫
        (suspensionComparison F₂ (basedCellular X) (k+1)).inv) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rfl

theorem suspensionCompatibility : Expected.suspensionCompatibility.{w} := by
  intro D A R U hD haw laws
  let hconn := connectingCompatibility D A R U hD haw laws
  refine ⟨fun X k => coneSuspension F₂ (basedCellular X) k, ?_, ?_, ?_⟩
  · intro X Y f k
    exact coneSuspension_natural F₂ (A := basedCellular X) (B := basedCellular Y) f k
  · intro X k h
    exact ⟨suspensionComparison F₂ (basedCellular X) (k+1),
      suspensionComparison_projection X (k+1), coneSuspension_boundary X k h⟩
  · intro X n j a
    let Y := X.toBasedSpace
    let S := suspension Y
    let P := conePair Y
    let e := coneSuspension F₂ (basedCellular X)
    let c := suspensionComparison F₂ (basedCellular X)
    let B := baseComparison F₂ Y
    let h := pairExact F₂ P
    have hb (k : ℕ) (x : reducedHC F₂ P.sub k) :
        (c ((k : ℤ)+1)).hom ((e (k : ℤ)).hom ((B (k : ℤ)).hom x)) =
          connecting h (k : ℤ) (k+1) (by simp) x :=
      congrArg (fun g : reducedHC F₂ P.sub k ⟶ reducedHCR F₂ P ((k : ℤ)+1) => g x)
        (coneSuspension_boundary X k h)
    let u := (B (n : ℤ)).inv a
    have hu : (B (n : ℤ)).hom u = a := by
      change ((B (n : ℤ)).inv ≫ (B (n : ℤ)).hom) a = a
      rw [Iso.inv_hom_id]
      rfl
    let hn : (n+j)+1 = (n+1)+j := by omega
    change U S.space (n+1) j ((e (n : ℤ)).hom a) =
      regrade (fun k => reducedHC F₂ S.space k) hn ((e (n+j : ℕ)).hom (U Y.space n j a))
    apply (ModuleCat.mono_iff_injective (c (((n+1)+j : ℕ) : ℤ)).hom).mp inferInstance
    rw [← hu, suspensionComparison_square laws]
    change reducedRelSquare R P (n+1) j
      ((c ((n : ℤ)+1)).hom ((e (n : ℤ)).hom ((B (n : ℤ)).hom u))) = _
    rw [hb n u]
    have eh : U Y.space n j ((B (n : ℤ)).hom u) =
        (B ((n+j : ℕ) : ℤ)).hom (U P.sub n j u) :=
      laws.reduced_natural (coneBaseMap Y) n j u
    rw [eh]
    have hc := regrade_morphism (reducedHC F₂ S.space) (reducedHCR F₂ P)
      (fun k => (c k).hom) hn ((e (n+j : ℕ)).hom ((B (n+j : ℕ)).hom (U P.sub n j u)))
    refine (reducedConnecting_square laws hconn P h n j u).trans ?_
    exact (congrArg (regrade (fun k => reducedHCR F₂ P k) hn)
      (hb (n+j) (U P.sub n j u)).symm).trans hc.symm

end Reduced

end JointGeometry.Cartan

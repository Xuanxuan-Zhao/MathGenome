import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFormsCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFormsMultiply

noncomputable section
open CategoryTheory Opposite AlgebraicTopology DoldKan HomologicalComplex
open scoped Simplicial
namespace JointTopology.Homotopy.DeRham
open PL PL.Integration Layers Compare SimpCochain
universe u
set_option backward.isDefEq.respectTransparency false
variable {K : SSet.{u}} (L : K.Subcomplex)

private abbrev pr (n : ℕ) : C L n →ₗ[ℚ] C L n := ((proj L).f n).hom

private lemma pr_normal (n) (y : C L n) : Normal L (pr L n y) := by
  have hp : proj L ≫ proj L = proj L := by
    unfold proj
    rw [← Functor.map_comp, ← op_comp, PInfty_idem]
  apply (fixed_iff L _).mp
  exact ConcreteCategory.congr_hom (congrArg (fun g : complex L ⟶ complex L => g.f n) hp) y

private lemma pr_chain (n) (y : C L n) :
    δc L n (pr L n y) = pr L (n+1) (δc L n y) :=
  ConcreteCategory.congr_hom ((proj L).comm n (n+1)) y

private lemma pr_cycle (n) (y : C L (n+1)) (hy : δc L (n+1) y = 0) :
    ∃ b : C L n, pr L (n+1) y = δc L n b + y := by
  let h : _root_.Homotopy (proj L) (𝟙 _) := (homotopyPInftyToId (X := diagram L)).unop
  have e := h.comm (n+1)
  rw [dNext_eq h.hom (show (ComplexShape.up ℕ).Rel (n+1) (n+2) from rfl),
    prevD_eq h.hom (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)] at e
  have t := ConcreteCategory.congr_hom e y
  let g : C L (n+2) →ₗ[ℚ] C L (n+1) := (h.hom (n+2) (n+1)).hom
  change pr L (n+1) y = g (δc L (n+1) y) +
    δc L n ((h.hom (n+1) n) y) + y at t
  rw [hy, map_zero, zero_add] at t
  exact ⟨_,t⟩

private def liftN {n} (y : C L n) (h : Normal L y) : NC n K :=
  ⟨⟨y.val, fun _ e => False.elim e⟩, h⟩

private lemma liftRel {n} (y : C L n) (h : Normal L y) :
    cp n L.ι (liftN L y h) = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact y.property _ x.property

private def lowerN {n} (z : NC n K) (h : cp n L.ι z = 0) : C L n :=
  ⟨z.val.val, fun x hx => congrArg (fun w : NC n (L : SSet) => w.val.val ⟨x,hx⟩) h⟩

variable {S : SimplexSystem} {P : PolynomialForms.{u} S} {I : Integral S}
  (M : Compare.Data P I)

private lemma liftD {n} (y : C L n) (h : Normal L y) :
    (M.d n K (liftN L y h)).val.val = (δc L n y).val := by
  rw [M.delta]
  funext x
  rw [faces (absSub K) n (liftN L y h).val x]
  exact (faces L n y x).symm

private lemma liftClosed {n} (y : C L n) (h : Normal L y) (hy : δc L n y = 0) :
    M.d n K (liftN L y h) = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [liftD L M y h,hy]
  rfl

/-- The absolute specialization has no restriction on the forms. -/
lemma restrictEmpty (Q : PolynomialForms.{u} S) (n) (a : Forms Q n K) :
    fp Q n (absSub K).ι a = 0 :=
  Compare.emptyZero (Compare.formsV Q n) K a

/-- The ordinary relative comparison uses precisely the same simplex values
and sends the differential to the relative coboundary. -/
lemma relativeCochain {n} (a : Forms P n K) (ha : fp P n L.ι a = 0) :
    ∃ y : C L n, values P M.F n a = y.val ∧
      values P M.F (n+1) (df P n K a) = (δc L n y).val := by
  have h : cp n L.ι (M.F n K a) = 0 := by rw [← M.nat, ha, map_zero]
  let y := lowerN L (M.F n K a) h
  refine ⟨y,rfl,?_⟩
  unfold values
  rw [M.chain]
  exact liftD L M y (M.F n K a).property

private lemma normalizePrimitive {n} (z : NC (n+1) K) (b : C L n)
    (hb : z.val.val = (δc L n b).val) :
    ∃ w, cp n L.ι w = 0 ∧ z = M.d n K w := by
  have hn : Normal L (δc L n b) := by
    intro x hx
    rw [← hb]
    exact z.property x hx
  refine ⟨_,liftRel L _ (pr_normal L n b),?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [liftD L M,pr_chain]
  have e : pr L (n+1) (δc L n b) = δc L n b := (fixed_iff L _).mpr hn
  rw [e,hb]

theorem classIso (hi : Laws S I) : ClassIso P M.F L := by
  obtain ⟨hz,hl,hh⟩ := Compare.relative M hi L.ι
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha da e
    exact hz a ha da (Subtype.ext (Subtype.ext e))
  · intro y hy
    have h : Normal L y := by intro x hx; rw [K.degenerate_zero] at hx; cases hx
    obtain ⟨a,ha,da,ea⟩ := hl 0 _ (map_zero _) (liftRel L y h) (map_zero _)
      ((map_zero _).trans (liftClosed L M y h hy).symm)
    exact ⟨a,ha,da,congrArg (fun z : NC 0 K => z.val.val) ea⟩
  · intro n a ha da b hb
    obtain ⟨w,hw,ew⟩ := normalizePrimitive L M (M.F _ K a) b hb
    cases n with
    | zero =>
      obtain ⟨z,hz',dz,_⟩ := hl a w ha hw da ew
      exact ⟨z,hz',dz⟩
    | succ n =>
      obtain ⟨z,_,hz',_,dz,_⟩ := hh n a w ha hw da ew
      exact ⟨z,hz',dz⟩
  · intro n y hy
    obtain ⟨c,hc⟩ := pr_cycle L n y hy
    have h := pr_normal L (n+1) y
    have e := liftClosed L M _ h (by rw [pr_chain,hy,map_zero])
    obtain ⟨a,b,ha,hb,da,ea⟩ := hh n 0 _ (map_zero _) (liftRel L _ h) (map_zero _)
      ((map_zero _).trans e.symm)
    refine ⟨a,lowerN L b hb + c,ha,da,?_⟩
    have t := congrArg (fun z : NC (n+1) K => z.val.val) ea
    change values P M.F _ a - (M.d n K b).val.val = (pr L (n+1) y).val at t
    have r := liftD L M (lowerN L b hb) (show Normal L (lowerN L b hb) from b.property)
    change (M.d n K b).val.val = _ at r
    rw [r,hc] at t
    rw [map_add]
    change values P M.F _ a - y.val = (δc L n (lowerN L b hb)).val + (δc L n c).val
    rw [sub_eq_iff_eq_add]
    rw [sub_eq_iff_eq_add] at t
    rw [t]
    change (δc L n c).val + y.val + _ = _
    abel

private lemma vanish {n} (a : Forms P n K) (ha : fp P n L.ι a = 0) :
    Product.vanishes P K L a.val := by
  intro m x hx
  have e : (P.pull L.ι).toAlgHom a.val = 0 := congrArg Subtype.val ha
  have t := P.eval_pull L.ι a.val ⦋m⦌ ⟨x,hx⟩
  rw [e,map_zero] at t
  exact t.symm

private lemma boundaryEval (H : ∀ n, Product.Local S n) (p : ℕ) (a b : (P.obj K).A)
    (h : ∀ n, Product.eval H P K n p a b ∈ rel L (op ⦋n⦌)) (n : ℕ) :
    Boundary L n (Product.boundary H P K p a b n) := by
  cases n with
  | zero => exact rfl
  | succ n =>
    let z : C L n := ⟨_, h n⟩
    exact ⟨z, funext fun x => (faces L n z x).symm⟩

theorem products (hi : Laws S I) : Products P M.F L := by
  obtain ⟨H,hH⟩ := Product.homotopy.{u} I hi
  obtain ⟨eqn,relH⟩ := hH P K
  intro p q a b da db hr
  have hv := hr.imp (vanish L a) (vanish L b)
  have h := boundaryEval (P := P) L H p a.val b.val (fun n => relH L n p _ _ hv) (p+q)
  have ea : (P.obj K).A.d a.val = 0 := congrArg Subtype.val da
  have eb : (P.obj K).A.d b.val = 0 := congrArg Subtype.val db
  convert h using 1
  funext x
  have t := eqn p q a.val b.val a.property b.property x
  rw [ea,eb] at t
  simp only [Product.eval, map_zero, LinearMap.zero_apply, mul_zero, add_zero] at t
  have ev (n) (z : Forms P n K) :
      values P M.F n z = fun y => I n (((P.obj K).ev ⦋n⦌ y).toAlgHom z.val) :=
    funext (M.ev n K z)
  rw [ev,ev,ev]
  exact t

theorem comparisonTheorem : polynomialComparison.{u} := by
  intro T Q
  refine ⟨Integration.existence T,?_⟩
  intro J hj
  obtain ⟨G,d,ev,del,ch,nat,abs,rels⟩ := Compare.deRham Q J hj
  let D : Compare.Data Q J := ⟨G,d,ev,del,ch,nat⟩
  refine ⟨G,d,ev,?_,nat,del,abs,rels,?_,fun X B => ⟨classIso B D hj,products B D hj⟩⟩
  · intro n X a
    rw [ch]
    exact del _ _ _
  · intro X x
    unfold values
    rw [ev]
    change J 0 (((Q.obj X).ev ⦋0⦌ x).toAlgHom 1) = 1
    rw [map_one]
    simpa only [map_one] using Compare.unitI hj 1

end JointTopology.Homotopy.DeRham

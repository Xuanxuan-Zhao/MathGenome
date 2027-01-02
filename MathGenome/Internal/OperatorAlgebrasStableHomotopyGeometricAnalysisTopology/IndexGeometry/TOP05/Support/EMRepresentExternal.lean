import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.ChainLongExactSequence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresentExternal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentSmashDetection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Products

noncomputable section
open CategoryTheory HomologicalComplex Opposite
open JointGeometry.Spectra.Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open Top03.Products.Expected
namespace IndexGeometry.TOP05.EMExternal
open EMRepresentSpec SmashSpec OrdinarySpec ProductSpec OrthogonalSpec SpaceBridge
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open LinearizeSpec (S SumAt)
open EMLettersSpec (IsLetter)
variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {p q : ℕ} {X Y X' Y' : BasedSpace.{u}}

def External (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (x : H X A p) (y : H Y B q)
    (z : H (smash X Y) C (p+q)) : Prop :=
  ∃ (w : Chains.relativeCohomology (fat X Y) C (p+q : ℕ))
    (μ : CrossOp (thick X) (thick Y) A B C p q),
    RepresentsCross _ _ m p q μ ∧
    hPull (downProd X Y) C (p+q) w =
      μ (hPull (down X) A p x) (hPull (down Y) B q y) ∧
    hPull (forgetK X Y) C (p+q) w = hPull (collapse X Y) C (p+q) z

lemma bijective {P Q : Pair.{u}} (f : P ⟶ Q) (n : ℕ)
    (h : isoOnGroups (relativeMap sing f) C) : Function.Bijective (hPull f C n) := by
  have hi : IsIso (homologyMap (relPull f C) (n : ℤ)) := EMSmashDetection.coIso _ _ h
  exact ⟨(ModuleCat.mono_iff_injective _).mp (inferInstanceAs
    (Mono (homologyMap (relPull f C) (n : ℤ)))),
    (ModuleCat.epi_iff_surjective _).mp (inferInstanceAs
    (Epi (homologyMap (relPull f C) (n : ℤ))))⟩

lemma exists_ext (cx : Nonempty (Spaces.basedCells X)) (cy : Nonempty (Spaces.basedCells Y))
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (x : H X A p) (y : H Y B q) :
    ∃ z, External m x y z := by
  obtain ⟨o,r,h⟩ := EMSmashDetection.comparison X Y cx cy
  obtain ⟨_,_,hd,_,hc⟩ := h C
  obtain ⟨μ,hμ,_⟩ := OrdinaryProducts.crossClasses _ _ A B C m p q (.inl ⟨o,r⟩)
  obtain ⟨w,hw⟩ := (bijective _ (p+q) hd).2
    (μ (hPull (down X) A p x) (hPull (down Y) B q y))
  obtain ⟨z,hz⟩ := (bijective _ (p+q) hc).2 (hPull (forgetK X Y) C (p+q) w)
  exact ⟨z,w,μ,hμ,hw,hz.symm⟩

lemma unique_ext (cx : Nonempty (Spaces.basedCells X)) (cy : Nonempty (Spaces.basedCells Y))
    {m : A →ₗ[ℤ] B →ₗ[ℤ] C} {x : H X A p} {y : H Y B q}
    {z t : H (smash X Y) C (p+q)} (hz : External m x y z) (ht : External m x y t) :
    z = t := by
  obtain ⟨o,r,h⟩ := EMSmashDetection.comparison X Y cx cy
  obtain ⟨_,_,hd,_,hc⟩ := h C
  obtain ⟨w,μ,hμ,hw,e⟩ := hz
  obtain ⟨v,ν,hν,hv,d⟩ := ht
  have he : μ = ν := (OrdinaryProducts.crossClasses _ _ A B C m p q
    (.inl ⟨o,r⟩)).unique hμ hν
  subst ν
  have he' := (bijective _ (p+q) hd).1 (hw.trans hv.symm)
  subst v
  exact (bijective _ (p+q) hc).1 (e.symm.trans d)

lemma comp_pull {P Q R : Pair.{u}} (a : P ⟶ Q) (b : Q ⟶ R)
    (C : Type u) [AddCommGroup C] (n : ℕ) (z : Chains.relativeCohomology R C n) :
    hPull (a ≫ b) C n z = hPull a C n (hPull b C n z) := by
  let T := relativeFunctor sing
  change (EMSmashDetection.co C (n : ℤ)).map (T.map (a ≫ b)).op z = _
  rw [T.map_comp,op_comp,Functor.map_comp]
  rfl

lemma square {P Q R T : Pair.{u}} {a : P ⟶ Q} {b : Q ⟶ T} {c : P ⟶ R} {d : R ⟶ T}
    (e : a ≫ b = c ≫ d) (C : Type u) [AddCommGroup C] (n : ℕ)
    (z : Chains.relativeCohomology T C n) :
    hPull a C n (hPull b C n z) = hPull c C n (hPull d C n z) := by
  rw [← comp_pull,e,comp_pull]

lemma natural_ext {m : A →ₗ[ℤ] B →ₗ[ℤ] C} {x : H X' A p} {y : H Y' B q}
    {z : H (smash X' Y') C (p+q)} (hz : External m x y z)
    (f : BasedMap X X') (g : BasedMap Y Y')
    (s : BasedMap (smash X Y) (smash X' Y'))
    (hs : ∀ a b, s (smashPoint _ _ a b) = smashPoint _ _ (f a) (g b)) :
    External m (pullH f A p x) (pullH g B q y) (pullH s C (p+q) z) := by
  obtain ⟨w,ν,hν,hw,e⟩ := hz
  obtain ⟨ef,esp,_⟩ := SmashComparison.natural f g
  have eg := (SmashComparison.natural g f).1
  have ho := And.intro (SmashComparison.thick_open X) (SmashComparison.thick_open Y)
  obtain ⟨μ,hμ,_⟩ := OrdinaryProducts.crossClasses _ _ A B C m p q (.inl ho)
  refine ⟨hPull (fatMap f g) C (p+q) w,μ,hμ,?_,?_⟩
  · unfold pullH
    rw [← square esp, hw, OrdinaryProducts.crossClassNatural (thickMap f) (thickMap g)
      A B C m p q μ ν (.inl ho) hμ hν, square ef, square eg]
  · let r := SmashComparison.km f g
    have er : r ≫ forgetK X' Y' = forgetK X Y ≫ fatMap f g := PairMap.ext _ _ rfl
    have es : r ≫ collapse X' Y' = collapse X Y ≫ pointed s := by
      apply PairMap.ext
      exact TopCat.ext (fun t => (hs t.1 t.2).symm)
    rw [← square er,e,square es]

abbrev join (x : S.{u} p) (y : S.{u} q) : S.{u} (p+q) :=
  ULift.up (directSum x.down y.down)

def Formula (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (F : BasedMap (smash (K A p) (K B q)) (K C (p+q))) : Prop :=
  ∀ (x : SumAt A (S p).point) (y : SumAt B (S q).point),
    F (smashPoint _ _ x y) = x.sum fun i a => y.sum fun j b =>
      symb C (p+q) (join i.val j.val) (m a b)

lemma on_letters {m : A →ₗ[ℤ] B →ₗ[ℤ] C}
    {F : BasedMap (smash (K A p) (K B q)) (K C (p+q))} (hF : Formula m F)
    (x : S.{u} p) (y : S.{u} q) (a : A) (b : B) :
    F (smashPoint _ _ (symb A p x a) (symb B q y b)) =
      symb C (p+q) (join x y) (m a b) := by
  rw [hF]
  by_cases hx : x = (S p).point
  · subst x
    have e : join (S.{u} p).point y = (S (p+q)).point := by
      unfold join
      cases y.down <;> rfl
    simp [symb,e]
  by_cases hy : y = (S q).point
  · subst y
    have e : join x (S.{u} q).point = (S (p+q)).point := by
      unfold join
      cases x.down <;> rfl
    simp [symb,e]
  unfold symb
  rw [Linearize.symbol_ne A _ _ hx, Linearize.symbol_ne B _ _ hy,
    Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

def SphereLaw (ι : Family.{u}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) : Prop :=
  ∀ (a : A) (b : B) (f : BasedMap (S p) (K A p)) (g : BasedMap (S q) (K B q)),
    IsLetter a f → IsLetter b g →
    ∀ j : BasedMap (smash (S p) (S q)) (K C (p+q)),
      (∀ x y, j (smashPoint _ _ x y) = symb C (p+q) (join x y) (m a b)) →
      External m (ev ι f) (ev ι g) (ev ι j)

theorem of_spheres (ι : Family.{u}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (F : BasedMap (smash (K A p) (K B q)) (K C (p+q))) (hF : Formula m F)
    (h : SphereLaw ι m p q) : External m (ι A p) (ι B q) (ev ι F) := by
  obtain ⟨z,hz⟩ := exists_ext (EMLetters.cells A p) (EMLetters.cells B q) m (ι A p) (ι B q)
  suffices z = ev ι F by rwa [← this]
  apply EMSmashDetection.detect A B C p q
  intro a b f g hf hg s hs
  have hj := h a b f g hf hg (F.comp s) (by
    intro x y
    change F (s _) = _
    rw [hs,hf x,hg y]
    exact on_letters hF x y a b)
  have he : ev ι (F.comp s) = pullH s C (p+q) (ev ι F) :=
    comp_pull (pointed s) (pointed F) C (p+q) (ι C (p+q))
  rw [← he]
  exact unique_ext (Linearize.sphere_cells p) (Linearize.sphere_cells q)
    (natural_ext hz f g s hs) hj


lemma mapped_symbol (m : B →ₗ[ℤ] C) (x : S.{u} q) (b : B) :
    Finsupp.mapRange m (map_zero m) (symb B q x b) = symb C q x (m b) := by
  by_cases e : x = (S q).point
  · subst x
    simp [symb]
  unfold symb
  rw [Linearize.symbol_ne B _ _ e,Linearize.symbol_ne C _ _ e,Finsupp.mapRange_single]

lemma coefficient_letter {ι : Family.{u}} (h : Coefficients ι)
    (m : B →ₗ[ℤ] C) (b : B) (g : BasedMap (S q) (K B q)) (hg : IsLetter b g)
    (j : BasedMap (S q) (K C q)) (hj : IsLetter (m b) j)
    (v : (RC (pt (S.{u} q)) B).cycles (q : ℤ)) (hv : rClass _ B q v = ev ι g) :
    ∃ c : (RC (pt (S.{u} q)) C).cycles (q : ℤ),
      rVal _ C q c = m.comp (rVal _ B q v) ∧ rClass _ C q c = ev ι j := by
  obtain ⟨k,hk,he⟩ := h B C m q
  have e : k.comp g = j := by
    ext x
    change k (g x) = j x
    rw [hk,hg x,hj x]
    exact mapped_symbol m x b
  simpa only [e] using he _ g v hv


lemma step_letter {ι : Family.{u}} (h : SuspensionLaw ι)
    (a : A) (f : BasedMap (S p) (K A p)) (f' : BasedMap (S (p+1)) (K A (p+1)))
    (hf : IsLetter a f) (hf' : IsLetter a f') :
    Suspended (ev ι f) (pullH (Linearize.sphereStep p) A (p+1) (ev ι f')) := by
  have e : (sigma A (Linearize.spectrum A) p).comp (suspMap f) =
      f'.comp (Linearize.sphereStep p) := by
    apply BasedMap.ext
    rintro ⟨t,x⟩
    change sigma A _ p (suspMk _ t (f x)) = f' (Linearize.sphereStep p (suspMk _ t x))
    rw [hf x,hf' _]
    exact Linearize.assembly_symbol A _ p t x a
  have ht := (h A (Linearize.spectrum A) p).2 _ (Linearize.sphere_cells p) f
  rw [e] at ht
  have he : ev ι (f'.comp (Linearize.sphereStep p)) =
      pullH (Linearize.sphereStep p) A (p+1) (ev ι f') :=
    comp_pull (pointed (Linearize.sphereStep p)) (pointed f') A (p+1) (ι A (p+1))
  rwa [he] at ht

abbrev vertex (X : BasedSpace.{u}) (x : X) :=
  (simplexEquiv X.space 0).symm (ContinuousMap.const _ x)

lemma zero_letter {ι : Family.{u}} (h : Normalized ι)
    (a : A) (f : BasedMap (S 0) (K A 0)) (hf : IsLetter a f) :
    ∃ c : (RC (pt (S.{u} 0)) A).cycles ((0 : ℕ) : ℤ),
      rClass _ A 0 c = ev ι f ∧
      rVal _ A 0 c (Finsupp.single (vertex (S 0) (ULift.up (unit 0))) 1) = a := by
  obtain ⟨c,hc,e⟩ := h A
  refine ⟨cyclesMap (relPull (pointed f) A) ((0 : ℕ) : ℤ) c,?_,?_⟩
  · rw [← RelativeLaws.rClass_pull,hc]
  · rw [RelativeLaws.rVal_pull,RelativeLaws.pull_single]
    have he : P202Specs.AlexanderWhitney.postSimplex (pointed f).map 0
        (vertex (S 0) (ULift.up (unit 0))) =
        vertex (K A 0) (symb A 0 (ULift.up (unit 0)) a) := by
      apply (simplexEquiv _ 0).injective
      unfold vertex
      refine (P202.SingularChains.simplexEquiv_postcomp (pointed f).map 0 _).trans ?_
      erw [Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact ContinuousMap.ext fun _ => hf _
    rw [he]
    exact e a


open P202Specs.ChainLES

/-- The positive connecting convention allows a lift with prescribed differential,
even when the output cycle was chosen independently of the lift. -/
lemma lift_prescribed (D : ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℤ))
    (h : DegreewiseShortExact D) (i j : ℤ) (e : (ComplexShape.up ℤ).Rel i j)
    (x : D.X₃.cycles i) (y : D.X₁.cycles j)
    (he : connecting h i j e (D.X₃.homologyπ i x) = D.X₁.homologyπ j y) :
    ∃ t : D.X₂.X i, D.g.f i t = D.X₃.iCycles i x ∧ D.X₂.d i j t = D.f.f j (D.X₁.iCycles j y) := by
  let z := D.X₃.iCycles i x
  have hz : D.X₃.d i j z = 0 := congrArg (fun f => f x) (D.X₃.iCycles_d i j)
  obtain ⟨t,ht,w,⟨hw,hw'⟩,_⟩ := P202.ChainLES.lifts_exist D h i j e z hz
  let k := (ComplexShape.up ℤ).next j
  let v := D.X₁.cyclesMk w k rfl (hw' k)
  have ev : D.X₁.iCycles j v = w := D.X₁.i_cyclesMk w k rfl (hw' k)
  have ex : D.X₃.cyclesMk z j ((ComplexShape.up ℤ).next_eq' e) hz = x := by
    apply (ModuleCat.mono_iff_injective (D.X₃.iCycles i)).mp inferInstance
    exact D.X₃.i_cyclesMk z j _ hz
  have hδ := P202.ChainLES.lift_formula D h i j e z hz t ht w hw (hw' k)
  change connecting h i j e (D.X₃.homologyπ i (D.X₃.cyclesMk z j _ hz)) =
    D.X₁.homologyπ j v at hδ
  rw [ex,he] at hδ
  have hy : D.X₁.homologyπ j (y-v) = 0 := by rw [map_sub,hδ,sub_self]
  have hb := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (D.X₁.sc j) (y-v)).mp hy
  change ∃ b : D.X₁.X ((ComplexShape.up ℤ).prev j),
    D.X₁.d _ j b = D.X₁.iCycles j (y-v) at hb
  rw [(ComplexShape.up ℤ).prev_eq' e] at hb
  obtain ⟨b,hb⟩ := hb
  change D.g.f i t = z at ht
  change D.f.f j w = D.X₂.d i j t at hw
  refine ⟨(show D.X₂.X i from t) + D.f.f i b,?_,?_⟩
  · have h0 : D.g.f i (D.f.f i b) = 0 :=
      congrArg (fun m => m b) (show D.f.f i ≫ D.g.f i = 0 from
        congrArg (fun m => m.f i) D.zero)
    rw [map_add,ht,h0,add_zero]
  · have h1 : D.X₂.d i j (D.f.f i b) = D.f.f j (D.X₁.d i j b) :=
      congrArg (fun m => m b) (D.f.comm i j)
    rw [map_add,h1,hb,map_sub,ev,map_sub,← hw,add_sub_cancel]

lemma cone_lift {X : BasedSpace.{u}} {A : Type u} [AddCommGroup A] {n : ℕ}
    (x : (RC (pt X) A).cycles (n : ℤ))
    (y : (RC (pt (suspension X)) A).cycles (n.succ : ℤ))
    (hs : Suspended (rClass _ A n x) (rClass _ A n.succ y)) :
    let f := BasedMap.id X
    let D := RC (pt (mappingCone f)) A
    ∃ (b : BasedMap (mappingCone f) (suspension X)) (t : D.X (n : ℤ)),
      CofiberSpec.Boundary f b ∧
      (relPull (pointed (coneInclusion f)) A).f (n : ℤ) t = (RC (pt X) A).iCycles _ x ∧
      D.d (n : ℤ) (n.succ : ℤ) t =
        (relPull (pointed b) A).f _ ((RC (pt (suspension X)) A).iCycles _ y) := by
  obtain ⟨b,q,k,hb,hq,_,_,he⟩ := hs
  let D := coneSeq (BasedMap.id X)
  let r := (contra A).map q.op
  let i := (n : ℤ)
  let j := (n.succ : ℤ)
  have eq : connecting k i j (by simp [i,j]) (rClass _ A n x) =
      ((D.op.map (contra A)).X₁.homologyπ j) (cyclesMap r j y) := by
    refine he.trans ?_
    exact congrArg (fun f => f y) (homologyπ_naturality r j)
  obtain ⟨t,ht,hd⟩ := lift_prescribed _ k i j (by simp [i,j]) x (cyclesMap r j y) eq
  refine ⟨b,t,hb,ht,hd.trans ?_⟩
  have hy : ((D.op.map (contra A)).X₁.iCycles j) (cyclesMap r j y) =
      r.f j ((RC (pt (suspension X)) A).iCycles j y) :=
    congrArg (fun f => f y) (cyclesMap_i r j)
  rw [hy]
  change (r ≫ (contra A).map D.g.op).f j _ =
    ((contra A).map (OrdinarySpec.push b).op).f j _
  unfold r
  rw [← Functor.map_comp,← op_comp,hq]
  rfl


lemma cone_cross_d {P Q : Pair.{u}} (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (t : (RC P A).X (p : ℤ)) (b : (RC Q B).cycles (q : ℤ)) :
    ProductSpec.d (cross m rfl (relVal _ A p t) (rVal _ B q b)) =
      cross m (by omega : p+1+q=p+q+1)
        (relVal _ A (p+1) ((RC P A).d (p : ℤ) ((p+1 : ℕ) : ℤ) t)) (rVal _ B q b) := by
  have e : ProductSpec.d (relVal _ A p t) =
      relVal _ A (p+1) ((RC P A).d (p : ℤ) ((p+1 : ℕ) : ℤ) t) := by
    apply LinearMap.ext
    intro z
    change (show (Chains.integralChains P).X (p : ℤ) →ₗ[ℤ] A from t)
      (relCoord P p (RelativeLaws.der P.space p z)) =
      (show (Chains.integralChains P).X (p : ℤ) →ₗ[ℤ] A from t)
      ((Chains.integralChains P).d ((p+1 : ℕ) : ℤ) p (relCoord P (p+1) z))
    rw [RelativeLaws.coordinate_d]
  rw [OrdinaryProducts.leibniz,e,RelativeLaws.closed Q b]
  simp [cross]


open RelativeLaws (ExactOn)
lemma open_exact {T : TopCat.{u}} (U V J : Set T) (hu : IsOpen U) (hv : IsOpen V)
    (e : U ∪ V = J) (z : (RC ⟨T,J⟩ C).cycles (p : ℤ))
    (he : ExactOn {U,V} (rVal ⟨T,J⟩ C p z)) : rClass ⟨T,J⟩ C p z = 0 := by
  have aux (W : Set T) (hw : IsOpen W) (eq : U ∪ V ∪ W = J)
      (h : W = V) : rClass ⟨T,J⟩ C p z = 0 := by
    clear e
    subst J
    have ht : ExactOn {U,V,W} (rVal ⟨T,U ∪ V ∪ W⟩ C p z) := by
      subst W
      simpa using he
    exact RelativeLaws.detect_open U V W hu hv hw C p z ht.1 ht.2
  exact aux V hv (by rw [Set.union_assoc,Set.union_self,e]) rfl

lemma open_cross {P Q : Pair.{u}} (hu : IsOpen P.subspace) (hv : IsOpen Q.subspace)
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (μ : CrossOp P Q A B C p q)
    (hμ : RepresentsCross P Q m p q μ) (a : (RC P A).cycles (p : ℤ))
    (b : (RC Q B).cycles (q : ℤ))
    (c : (RC (boxPair P Q) C).cycles ((p+q : ℕ) : ℤ))
    (he : ExactOn {(productSubspaces P Q).left,(productSubspaces P Q).right}
      (rVal _ C (p+q) c - cross m rfl (rVal _ A p a) (rVal _ B q b))) :
    rClass _ C (p+q) c = μ (rClass _ A p a) (rClass _ B q b) := by
  obtain ⟨z,hz,h⟩ := RelativeLaws.cross_difference OrdinaryProducts.sumCoordinates P Q m μ hμ a b
  rw [← hz]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply open_exact (productSubspaces P Q).left (productSubspaces P Q).right
    _ (hu.preimage continuous_fst) (hv.preimage continuous_snd) rfl
  rw [map_sub]
  have hh := he.sub h
  rw [sub_sub_sub_cancel_right] at hh
  exact hh


open P202Specs.AlexanderWhitney (productMap)
lemma external_of_exact (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC (pt X) A).cycles (p : ℤ)) (b : (RC (pt Y) B).cycles (q : ℤ))
    (c : (RC (fat X Y) C).cycles ((p+q : ℕ) : ℤ))
    (z : H (smash X Y) C (p+q))
    (hz : hPull (forgetK X Y) C (p+q) (rClass _ C (p+q) c) =
      hPull (collapse X Y) C (p+q) z)
    (he : ExactOn {(productSubspaces (pt X) (pt Y)).left,(productSubspaces (pt X) (pt Y)).right}
      (rVal (boxPair (pt X) (pt Y)) C (p+q) c - cross m rfl (rVal _ A p a) (rVal _ B q b))) :
    External m (rClass _ A p a) (rClass _ B q b) z := by
  have hx := SmashComparison.thick_open X
  have hy := SmashComparison.thick_open Y
  obtain ⟨μ,hμ,_⟩ := OrdinaryProducts.crossClasses _ _ A B C m p q (.inl ⟨hx,hy⟩)
  refine ⟨_,μ,hμ,?_,hz⟩
  rw [RelativeLaws.rClass_pull,RelativeLaws.rClass_pull,RelativeLaws.rClass_pull]
  apply open_cross hx hy m μ hμ
  erw [RelativeLaws.rVal_pull (downProd X Y) c,RelativeLaws.rVal_pull (down X) a,RelativeLaws.rVal_pull (down Y) b,
    ← OrdinaryProducts.natural (down X).map (down Y).map A B C m p q]
  apply (RelativeLaws.pull_diff (productMap (down X).map (down Y).map) he).refine
  intro U hU
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hU
  rcases hU with rfl|rfl
  · exact ⟨_,Set.mem_insert _ _,fun _ h => (down X).mapsTo h⟩
  · exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_singleton _),fun _ h => (down Y).mapsTo h⟩

lemma total_by_vec {n : ℕ} {x y : Total 0 n} (e : x.vec = y.vec) : x = y := by
  have he : x.emb = y.emb := by
    ext t i
    rw [Subsingleton.elim t 0,map_zero,map_zero]
  cases x
  cases y
  congr

lemma transported_point {n k : ℕ} (e : n = k) (x : Total 0 n) (y : Total 0 k)
    (h : ∀ i : Fin n, x.vec i = y.vec (Fin.cast e i)) :
    (e ▸ (ULift.up (OnePoint.some x) : S.{u} n) : S.{u} k) = ULift.up (OnePoint.some y) := by
  subst k
  have : x = y := total_by_vec (by ext i; exact h i)
  rw [this]

lemma left_unit (x : S.{u} q) :
    join (ULift.up (unit 0) : S.{u} 0) x = (Nat.zero_add q).symm ▸ x := by
  obtain ⟨x⟩ := x
  cases x using OnePoint.rec with
  | infty =>
    have h (n k : ℕ) (e : n = k) : (e ▸ (S.{u} n).point : S.{u} k) = (S.{u} k).point := by
      subst k; rfl
    exact (h q _ (Nat.zero_add q).symm).symm
  | coe x =>
    symm
    apply transported_point
    intro i
    let v := WithLp.toLp 2 ((0 : V 0),x.vec)
    have h := congrArg (fun t : WithLp 2 (V 0 × V q) => t.ofLp.2 i)
      ((split 0 q).apply_symm_apply v)
    change x.vec i = (split 0 q).symm v (Fin.cast _ i)
    rw [show Fin.cast (Nat.zero_add q).symm i = Fin.natAdd 0 i from Fin.ext (Nat.zero_add _).symm]
    exact h.symm

abbrev onePt : S.{u} 0 := ULift.up (unit 0)

lemma dichotomy (x : S.{u} 0) : x = (S 0).point ∨ x = onePt := by
  obtain ⟨x⟩ := x
  cases x using OnePoint.rec with
  | infty => exact .inl rfl
  | coe x => exact .inr (ULift.ext (congrArg OnePoint.some
      (total_by_vec (Subsingleton.elim _ _))))

lemma zero_discrete : DiscreteTopology (S.{u} 0) := by
  have : Finite (S.{u} 0) := Set.finite_univ_iff.mp (by
    apply (Set.finite_singleton onePt |>.insert (S.{u} 0).point).subset
    intro x _
    exact dichotomy x)
  have : T2Space (S.{u} 0) := inferInstanceAs (T2Space (ULift.{u} (J 0 0)))
  infer_instance

open Classical in
def projectZero (Y : BasedSpace.{u}) : fat (S 0) Y ⟶ pt Y := by
  let f : S.{u} 0 × Y → Y := fun z => if z.1 = (S 0).point then Y.point else z.2
  have hd := zero_discrete.{u}
  have h : Continuous f := by
    have hc : IsClopen {z : S.{u} 0 × Y | z.1 = (S 0).point} :=
      (isClopen_discrete {(S.{u} 0).point}).preimage continuous_fst
    apply Continuous.if _ continuous_const continuous_snd
    rw [isClopen_iff_frontier_eq_empty.mp hc]
    simp
  refine ⟨TopCat.ofHom ⟨f,h⟩,?_⟩
  intro z hz
  change f z = Y.point
  rcases hz with h|h
  · exact ite_eq_left h
  · unfold f
    split
    · rfl
    · exact h

lemma ne_base : onePt.{u} ≠ (S 0).point := fun h => OnePoint.coe_ne_infty _
  (congrArg (fun z : S.{u} 0 => z.down) h)

open P202Specs.AlexanderWhitney
lemma zero_section {T : TopCat.{u}} (s : Simplex (productSpace (S.{u} 0).space T) q) :
    ∃ x : S.{u} 0, ∀ z, (simplexEquiv _ q s z).1 = x := by
  have := zero_discrete.{u}
  let t := simplexEquiv _ q s
  let z : Convexity.StdSimplex ℝ (Fin (q+1)) := Classical.ofNonempty
  exact ⟨(t z).1,fun _ => PreconnectedSpace.constant inferInstance
    (continuous_fst.comp t.continuous)⟩

lemma zero_preimage (Y : BasedSpace.{u}) (s : Simplex (fat (S 0) Y).space q)
    {x : S.{u} 0} (h : ∀ z, (simplexEquiv _ q s z).1 = x) :
    postSimplex (firstProjection (S 0).space Y.space) 0 (interval s 0 0 (by omega)) =
      (simplexEquiv (S 0).space 0).symm (ContinuousMap.const _ x) := by
  rw [P202.AlexanderWhitney.post_interval]
  let a := (simplexEquiv (S 0).space q).symm (ContinuousMap.const _ x)
  have he : postSimplex (firstProjection (S 0).space Y.space) q s = a := by
    apply (simplexEquiv _ _).injective
    refine (P202.SingularChains.simplexEquiv_postcomp _ q s).trans ?_
    unfold a
    rw [Equiv.apply_symm_apply]
    exact ContinuousMap.ext h
  rw [he]
  apply (simplexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  rw [P202.AlexanderWhitney.interval_continuous]
  unfold a
  rw [Equiv.apply_symm_apply]
  rfl

abbrev constantSimplex (Y : BasedSpace.{u}) (q : ℕ) :=
  (simplexEquiv Y.space q).symm (ContinuousMap.const _ Y.point)

lemma project_simplex (s : Simplex (fat (S 0) Y).space q)
    (h : ∀ z, (simplexEquiv _ q s z).1 = onePt) :
    postSimplex (projectZero Y).map q s =
      postSimplex (secondProjection (S 0).space Y.space) q s := by
  apply (simplexEquiv _ _).injective
  refine (P202.SingularChains.simplexEquiv_postcomp _ q s).trans
    (Eq.trans ?_ (P202.SingularChains.simplexEquiv_postcomp _ q s).symm)
  apply ContinuousMap.ext
  intro z
  classical
  exact ite_eq_right (fun e => ne_base ((h z).symm.trans e))

lemma project_base (s : Simplex (fat (S 0) Y).space q)
    (h : ∀ z, (simplexEquiv _ q s z).1 = (S 0).point) :
    postSimplex (projectZero Y).map q s = constantSimplex Y q := by
  apply (simplexEquiv Y.space q).injective
  refine (P202.SingularChains.simplexEquiv_postcomp _ q s).trans ?_
  unfold constantSimplex
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro z
  classical
  exact ite_eq_left (h z)

lemma constant_val (a : (RC (pt Y) A).cycles (q : ℤ)) :
    rVal _ A q a (Finsupp.single (constantSimplex Y q) 1) = 0 := by
  let P := pt Y
  let s := (simplexEquiv P.sub q).symm (ContinuousMap.const _ (⟨Y.point,rfl⟩ : P.sub))
  have e : postSimplex P.inclusion q s = constantSimplex Y q := by
    apply (simplexEquiv Y.space q).injective
    refine (P202.SingularChains.simplexEquiv_postcomp P.inclusion q s).trans ?_
    unfold s constantSimplex
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl
  have h : pull P.inclusion (rVal P A q a) = 0 := OrdinaryProducts.rel_restrict _ _
  rw [← e,← RelativeLaws.pull_single,h]
  rfl

lemma project_cross (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (a : A)
    (u : (RC (pt (S.{u} 0)) A).cycles ((0 : ℕ) : ℤ))
    (hu : rVal _ A 0 u (Finsupp.single (vertex (S 0) onePt) 1) = a)
    (v : (RC (pt Y) B).cycles (q : ℤ)) :
    pull (projectZero Y).map ((m a).comp (rVal _ B q v)) =
      cross m (Nat.zero_add q) (rVal _ A 0 u) (rVal _ B q v) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ
    (P202Specs.SingularChains.Chains ℤ (fat (S 0) Y).space q)).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne,RelativeLaws.cross_cup,RelativeLaws.pull_single,LinearMap.comp_apply]
  erw [RelativeLaws.cup_single,RelativeLaws.pull_single,RelativeLaws.pull_single,P202.AlexanderWhitney.interval_self]
  obtain ⟨x,hx⟩ := zero_section s
  erw [zero_preimage Y s hx]
  rcases dichotomy x with rfl|rfl
  · erw [project_base s hx,constant_val v,constant_val u]
    simp
  · erw [project_simplex s hx,hu]

lemma shifted_letter {ι : Family.{u}} (h : Coefficients ι)
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (a : A) (b : B) (g : BasedMap (S q) (K B q)) (hg : IsLetter b g)
    (u : (RC (pt (S.{u} 0)) A).cycles ((0 : ℕ) : ℤ))
    (hu : rVal _ A 0 u (Finsupp.single (vertex (S 0) onePt) 1) = a)
    (v : (RC (pt (S.{u} q)) B).cycles (q : ℤ)) (hv : rClass _ B q v = ev ι g)
    (n : ℕ) (e : q = n) :
    ∃ (k : BasedMap (S q) (K C n)) (w : (RC (pt (S.{u} q)) C).cycles (n : ℤ)),
      (∀ y, k y = symb C n (e ▸ y) (m a b)) ∧ rClass _ C n w = ev ι k ∧
      pull (projectZero (S q)).map (rVal _ C n w) =
        cross m ((Nat.zero_add q).trans e) (rVal _ A 0 u) (rVal _ B q v) := by
  subst n
  obtain ⟨k,hk⟩ := EMLetters.exists_letter C q (m a b)
  obtain ⟨w,hw,ew⟩ := coefficient_letter h (m a) b g hg k hk v hv
  refine ⟨k,w,hk,ew,?_⟩
  rw [hw]
  exact project_cross m a u hu v

theorem sphere_zero {ι : Family.{u}} (h : Normalized ι) (hc : Coefficients ι)
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (q : ℕ) : SphereLaw ι m 0 q := by
  intro a b f g hf hg j hj
  obtain ⟨u,eu,hu⟩ := zero_letter h a f hf
  obtain ⟨v,hv⟩ := RelativeLaws.reps _ _ q (ev ι g)
  obtain ⟨k,w,hk,ew,hw⟩ := shifted_letter hc m a b g hg u hu v hv (0+q) (Nat.zero_add q).symm
  let r := projectZero (S.{u} q)
  have e : forgetK (S 0) (S q) ≫ r ≫ pointed k =
      collapse (S 0) (S q) ≫ pointed j := by
    apply PairMap.ext
    apply TopCat.ext
    rintro ⟨x,y⟩
    change k (r.map (x,y)) = j (smashPoint _ _ x y)
    rw [hj]
    rcases dichotomy x with rfl|rfl
    · have er : r.map ((S 0).point,y) = (S q).point := r.mapsTo (Or.inl rfl)
      have ej : join (S.{u} 0).point y = (S (0+q)).point := by
        unfold join
        cases y.down <;> rfl
      rw [er,k.point_eq,ej]
      rw [symb,Linearize.symbol_base]
      rfl
    · have er : r.map (onePt,y) = y := by
        classical
        exact ite_eq_right ne_base
      rw [er,hk,left_unit]
  rw [← eu,← hv]
  refine external_of_exact m u v (cyclesMap (relPull r C) ((0+q : ℕ) : ℤ) w) (ev ι j) ?_ ?_
  · rw [← RelativeLaws.rClass_pull,ew]
    unfold ev pullH
    rw [← comp_pull r (pointed k)]
    exact square e C (0+q) (ι C (0+q))
  · erw [RelativeLaws.rVal_pull r w,hw,sub_self]
    exact RelativeLaws.exact_zero


def catV (x : V p) (y : V q) : V (p+q) :=
  (split p q).symm (WithLp.toLp 2 (x,y))

lemma catV_left (x : V p) (y : V q) (i : Fin p) :
    catV x y (Fin.castAdd q i) = x i :=
  congrArg (fun w : WithLp 2 (V p × V q) => w.ofLp.1 i)
    ((split p q).apply_symm_apply (WithLp.toLp 2 (x,y)))

lemma catV_right (x : V p) (y : V q) (i : Fin q) :
    catV x y (Fin.natAdd p i) = y i :=
  congrArg (fun w : WithLp 2 (V p × V q) => w.ofLp.2 i)
    ((split p q).apply_symm_apply (WithLp.toLp 2 (x,y)))

abbrev consV (r : ℝ) (x : V p) : V (p+1) :=
  (standard p r).vec + (standard p r).emb x

lemma consV_zero (r : ℝ) (x : V p) : consV r x 0 = r := by
  simp [consV,standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single]

lemma consV_succ (r : ℝ) (x : V p) (i : Fin p) : consV r x i.succ = x i := by
  simp [consV,standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single]

lemma prepend_cat (r : ℝ) (x : V p) (y : V q) (i : Fin (p+1+q)) :
    catV (consV r x) y i = consV r (catV x y) (Fin.cast (Nat.succ_add p q) i) := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := p+1) (n := q)).surjective i
  cases j with
  | inl j =>
    rw [finSumFinEquiv_apply_left,catV_left]
    cases j using Fin.cases with
    | zero =>
      rw [show Fin.cast (Nat.succ_add p q) (Fin.castAdd q 0) = 0 by rfl,consV_zero,consV_zero]
    | succ j =>
      rw [show Fin.cast (Nat.succ_add p q) (Fin.castAdd q j.succ) =
        (Fin.castAdd q j).succ by rfl,consV_succ,consV_succ,catV_left]
  | inr j =>
    rw [finSumFinEquiv_apply_right,catV_right]
    rw [show Fin.cast (Nat.succ_add p q) (Fin.natAdd (p+1) j) =
      (Fin.natAdd p j).succ by apply Fin.ext; simp; omega,consV_succ,catV_right]

open scoped unitInterval

abbrev stepPoint (t : I) (x : S.{u} p) : S.{u} (p+1) :=
  ULift.up (compose (OrthogonalSpec.circle p t) x.down)

lemma transport_base {n k : ℕ} (e : n = k) :
    (e ▸ (S.{u} n).point : S.{u} k) = (S.{u} k).point := by
  subst k; rfl

lemma join_step (t : I) (x : S.{u} p) (y : S.{u} q) :
    ((Nat.succ_add p q) ▸ join (stepPoint t x) y : S.{u} (p+q).succ) =
      stepPoint t (join x y) := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  unfold stepPoint join OrthogonalSpec.circle
  split
  · cases x using OnePoint.rec <;> cases y using OnePoint.rec
    all_goals try exact transport_base (Nat.succ_add p q)
    apply transported_point
    exact prepend_cat _ _ _
  · cases y using OnePoint.rec <;> exact transport_base (Nat.succ_add p q)

abbrev cone (X : BasedSpace.{u}) := mappingCone (BasedMap.id X)

lemma join_left (y : S.{u} q) : join (S.{u} p).point y = (S (p+q)).point := by
  unfold join
  cases y.down <;> rfl

lemma join_right (x : S.{u} p) : join x (S.{u} q).point = (S (p+q)).point := by
  unfold join
  cases x.down <;> rfl

def joinPair (p q : ℕ) : fat (S.{u} p) (S q) ⟶ pt (S (p+q)) := by
  have hc : Continuous (fun z : S.{u} p × S.{u} q => join z.1 z.2) :=
    continuous_uliftUp.comp (Enriched.dsC.comp
      ((continuous_uliftDown.comp continuous_fst).prodMk (continuous_uliftDown.comp continuous_snd)))
  refine ⟨TopCat.ofHom ⟨_,hc⟩,?_⟩
  rintro ⟨x,y⟩ (hx|hy)
  · change x = (S p).point at hx
    subst x
    exact join_left y
  · change y = (S q).point at hy
    subst y
    exact join_right x

def coneJoin (p q : ℕ) : C(cone (S.{u} p) × S.{u} q, cone (S (p+q))) := by
  let X := S.{u} p
  let Y := S.{u} q
  let Z := S.{u} (p+q)
  have : CompactSpace Y := inferInstanceAs (CompactSpace (ULift.{u} (J 0 q)))
  have : T2Space Y := inferInstanceAs (T2Space (ULift.{u} (J 0 q)))
  let r := BasedMap.id Z
  let j : C(X × Y,Z) := (joinPair p q).map.hom
  let b := ((coneInclusion r).hom.comp j).curry
  let v : C(I × X, C(Y,cone Z)) := ((coneCylinder r).comp
    (show C((I × X) × Y,I × Z) from
      ⟨fun z => (z.1.1,j (z.1.2,z.2)),by fun_prop⟩)).curry
  let w : C(X ⊕ (I × X),C(Y,cone Z)) :=
    ⟨Sum.elim b v,continuous_sumElim.mpr ⟨b.continuous,v.continuous⟩⟩
  have hw : ∀ a c, coneRel (BasedMap.id X) a c → w a = w c := by
    intro a c h
    apply ContinuousMap.ext
    intro y
    cases h with
    | bottom x => exact coneCylinder_zero r (j (x,y))
    | top x =>
      change coneCylinder r (1,j (x,y)) = coneInclusion r (join (S p).point y)
      rw [coneCylinder_one,join_left]
      rfl
    | base t =>
      change coneCylinder r (t,join (S p).point y) = coneInclusion r (join (S p).point y)
      rw [join_left,coneCylinder_point]
      rfl
  exact (show C(cone X,C(Y,cone Z)) from
    ⟨Quot.lift w hw,continuous_quot_lift _ w.continuous⟩).uncurry

lemma coneJoin_bottom (x : S.{u} p) (y : S.{u} q) :
    coneJoin p q (coneInclusion (BasedMap.id _) x,y) =
      coneInclusion (BasedMap.id _) (join x y) := rfl

lemma coneJoin_cylinder (t : I) (x : S.{u} p) (y : S.{u} q) :
    coneJoin p q (coneCylinder (BasedMap.id _) (t,x),y) =
      coneCylinder (BasedMap.id _) (t,join x y) := rfl

lemma coneJoin_right (x : cone (S.{u} p)) :
    coneJoin p q (x,(S q).point) = (cone (S (p+q))).point := by
  induction x using Quot.ind with
  | _ z =>
    rcases z with x|⟨t,x⟩
    · exact (coneJoin_bottom x (S q).point).trans
        (congrArg (coneInclusion (BasedMap.id _)) (join_right _))
    · exact (coneJoin_cylinder t x (S q).point).trans
        ((congrArg (fun u => coneCylinder (BasedMap.id _) (t,u)) (join_right _)).trans
          (coneCylinder_point _ _))

def coneJoinPair (p q : ℕ) :
    fat (cone (S.{u} p)) (S q) ⟶ pt (cone (S (p+q))) := by
  refine ⟨TopCat.ofHom (coneJoin p q),?_⟩
  rintro ⟨x,y⟩ (hx|hy)
  · change x = (cone (S p)).point at hx
    subst x
    exact (coneJoin_bottom (S p).point y).trans
      (congrArg (coneInclusion (BasedMap.id _)) (join_left _))
  · change y = (S q).point at hy
    subst y
    exact coneJoin_right x

lemma step_eq (t : I) (x : S.{u} p) : Linearize.sphereStep p (suspMk _ t x) = stepPoint t x := rfl

lemma coneJoin_boundary
    {b : BasedMap (cone (S.{u} p)) (suspension (S p))}
    {c : BasedMap (cone (S.{u} (p+q))) (suspension (S (p+q)))}
    (hb : CofiberSpec.Boundary (BasedMap.id _) b)
    (hc : CofiberSpec.Boundary (BasedMap.id _) c)
    (x : cone (S.{u} p)) (y : S.{u} q) :
    ((Nat.succ_add p q) ▸ join (Linearize.sphereStep p (b x)) y : S.{u} (p+q).succ) =
      Linearize.sphereStep (p+q) (c (coneJoin p q (x,y))) := by
  induction x using Quot.ind with
  | _ z =>
    rcases z with x|⟨t,x⟩
    · change ((Nat.succ_add p q) ▸ join (Linearize.sphereStep p
        (b (coneInclusion (BasedMap.id _) x))) y : S.{u} (p+q).succ) =
          Linearize.sphereStep (p+q) (c (coneInclusion (BasedMap.id _) (join x y)))
      rw [hb.1,hc.1,BasedMap.point_eq,BasedMap.point_eq,join_left]
      exact transport_base _
    · change ((Nat.succ_add p q) ▸ join (Linearize.sphereStep p
        (b (coneCylinder (BasedMap.id _) (t,x)))) y : S.{u} (p+q).succ) =
          Linearize.sphereStep (p+q) (c (coneCylinder (BasedMap.id _) (t,join x y)))
      rw [hb.2,hc.2]
      rw [step_eq,step_eq]
      exact join_step t x y

def JoinLaw (ι : Family.{u}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ) : Prop :=
  ∀ (a : A) (b : B) (f : BasedMap (S p) (K A p)) (g : BasedMap (S q) (K B q))
    (l : BasedMap (S (p+q)) (K C (p+q))),
    IsLetter a f → IsLetter b g → IsLetter (m a b) l →
    ∃ (u : (RC (pt (S.{u} p)) A).cycles (p : ℤ))
      (v : (RC (pt (S.{u} q)) B).cycles (q : ℤ))
      (w : (RC (pt (S.{u} (p+q))) C).cycles ((p+q : ℕ) : ℤ)),
      rClass _ A p u = ev ι f ∧ rClass _ B q v = ev ι g ∧ rClass _ C (p+q) w = ev ι l ∧
      ExactOn {(productSubspaces (pt (S p)) (pt (S q))).left,
          (productSubspaces (pt (S p)) (pt (S q))).right}
        (rVal (boxPair (pt (S p)) (pt (S q))) C (p+q)
          (cyclesMap (relPull (joinPair p q) C) ((p+q : ℕ) : ℤ) w) -
          cross m rfl (rVal _ A p u) (rVal _ B q v))

lemma spheres_of_join {ι : Family.{u}} {m : A →ₗ[ℤ] B →ₗ[ℤ] C}
    (h : JoinLaw ι m p q) : SphereLaw ι m p q := by
  intro a b f g hf hg j hj
  obtain ⟨l,hl⟩ := EMLetters.exists_letter C (p+q) (m a b)
  obtain ⟨u,v,w,eu,ev',ew,e⟩ := h a b f g l hf hg hl
  rw [← eu,← ev']
  let r := joinPair.{u} p q
  refine external_of_exact m u v (cyclesMap (relPull r C) ((p+q : ℕ) : ℤ) w) (ev ι j) ?_ ?_
  · have eq : forgetK (S p) (S q) ≫ r ≫ pointed l =
        collapse (S p) (S q) ≫ pointed j := by
      apply PairMap.ext
      apply TopCat.ext
      rintro ⟨x,y⟩
      exact (hl (join x y)).trans (hj x y).symm
    rw [← RelativeLaws.rClass_pull,ew]
    unfold ev pullH
    rw [← comp_pull r (pointed l)]
    exact square eq C (p+q) (ι C (p+q))
  · exact e

def castSphere {q n : ℕ} (e : q = n) : BasedMap (S.{u} q) (S n) :=
  e ▸ BasedMap.id (S q)

lemma castSphere_apply {q n : ℕ} (e : q = n) (x : S.{u} q) :
    castSphere e x = e ▸ x := by subst n; rfl

lemma transport_letter {ι : Family.{u}} {n : ℕ} (e : q = n) (c : C)
    (l : BasedMap (S n) (K C n)) (hl : IsLetter c l)
    (k : BasedMap (S q) (K C n)) (hk : ∀ y, k y = symb C n (e ▸ y) c)
    (w : (RC (pt (S.{u} q)) C).cycles (n : ℤ)) (hw : rClass _ C n w = ev ι k) :
    ∃ w' : (RC (pt (S.{u} n)) C).cycles (n : ℤ),
      rClass _ C n w' = ev ι l ∧
      pull (pointed (castSphere e)).map (rVal _ C n w') = rVal _ C n w := by
  subst n
  have h : k = l := BasedMap.ext fun y => (hk y).trans (hl y).symm
  subst k
  exact ⟨w,hw,OrdinaryProducts.pull_id _⟩

lemma join_zero {ι : Family.{u}} (h : Normalized ι) (hc : Coefficients ι)
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (q : ℕ) : JoinLaw ι m 0 q := by
  intro a b f g l hf hg hl
  obtain ⟨u,eu,hu⟩ := zero_letter h a f hf
  obtain ⟨v,hv⟩ := RelativeLaws.reps _ _ q (ev ι g)
  let e := (Nat.zero_add q).symm
  obtain ⟨k,w,hk,ew,hw⟩ := shifted_letter hc m a b g hg u hu v hv (0+q) e
  obtain ⟨w',ew',hw'⟩ := transport_letter e (m a b) l hl k hk w ew
  have eq : joinPair.{u} 0 q = projectZero (S q) ≫ pointed (castSphere e) := by
    apply PairMap.ext
    apply TopCat.ext
    rintro ⟨x,y⟩
    change join x y = castSphere e ((projectZero (S q)).map (x,y))
    rcases dichotomy x with rfl|rfl
    · have er : (projectZero (S q)).map ((S 0).point,y) = (S q).point :=
        (projectZero (S q)).mapsTo (Or.inl rfl)
      rw [er,BasedMap.point_eq,join_left]
    · have er : (projectZero (S q)).map (onePt,y) = y := by
        classical
        exact ite_eq_right ne_base
      rw [er,castSphere_apply,left_unit]
  refine ⟨u,v,w',eu,hv,ew',?_⟩
  erw [RelativeLaws.rVal_pull (joinPair 0 q) w',eq]
  have he := RelativeLaws.pull_comp (projectZero (S.{u} q)).map
    (pointed (castSphere e)).map (rVal _ C (0+q) w')
  rw [hw',hw] at he
  erw [← he,sub_self]
  exact RelativeLaws.exact_zero

theorem of_join_step {ι : Family.{u}} (h : Normalized ι) (hc : Coefficients ι)
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (q : ℕ)
    (step : ∀ n, JoinLaw ι m n q → JoinLaw ι m (n+1) q)
    (F : BasedMap (smash (K A p) (K B q)) (K C (p+q))) (hF : Formula m F) :
    External m (ι A p) (ι B q) (ev ι F) := by
  have allLevels : ∀ n, JoinLaw ι m n q := Nat.rec (join_zero h hc m q) step
  exact of_spheres ι m F hF (spheres_of_join (allLevels p))


open P202.RelativeCupProduct (sumChainMap)
open P202.ThomClass
open EMSmashDetection (tm tensorEquiv co coIso extN)

abbrev pairN (P : Pair.{u}) := nonnegative ℤ ℤ P
abbrev pairMapN {P R : Pair.{u}} (f : P ⟶ R) :=
  relativeMap (chainFunctor ℤ ℤ) f

lemma pair_he {P R : Pair.{u}} (f : P ⟶ R) (h : QuasiIso (pairMapN f)) :
    ∃ e : HomotopyEquiv (pairN P) (pairN R), e.hom = pairMapN f := by
  have proj (T : Pair.{u}) (n : ℕ) : Projective ((pairN T).X n) := by
    obtain ⟨b,_⟩ := P202.RelativeSingularChains.quotient_basis ℤ T n
    exact ModuleCat.projective_of_free b
  exact (@ChainComplex.quasiIso_iff_of_projective _ _ _ _ _ (proj P) (proj R) _).mp h

lemma product_mono {P R Q : Pair.{u}} (f : P ⟶ R)
    (h : QuasiIso (pairMapN f)) (C : Type u) [AddCommGroup C] (i : ℤ) :
    Mono ((co C i).map (sumChainMap ℤ (productPairMap f (𝟙 Q))).op) := by
  obtain ⟨e⟩ := Top03.Products.quotientEZ_exists.{0,u} ℤ
  obtain ⟨a,ha⟩ := pair_he f h
  have he : pairMapN (𝟙 Q) = 𝟙 _ :=
    (relativeFunctor (chainFunctor ℤ ℤ)).map_id Q
  obtain ⟨b,hb⟩ := tensorEquiv a (HomotopyEquiv.refl (pairN Q))
  change b.hom = tm a.hom (𝟙 _) at hb
  rw [ha,← he] at hb
  have h1 : IsIso ((co C i).map (extN.map b.hom).op) :=
    coIso _ i (Ordinary.isoOfEquiv (nonnegativeExtendHomotopyEquiv ℤ b) C)
  have h2 : IsIso ((co C i).map (e.shuffle R Q).op) := coIso _ i
    (Ordinary.isoOfEquiv (show HomotopyEquiv _ _ from
      ⟨e.shuffle R Q,e.aw _ _,e.shuffle_aw _ _,e.aw_shuffle _ _⟩) C)
  have hs : extN.map b.hom ≫ e.shuffle R Q =
      e.shuffle P Q ≫ sumChainMap ℤ (productPairMap f (𝟙 Q)) := by
    rw [hb]
    exact e.shuffle_natural f (𝟙 Q)
  have hh := congrArg (fun k => (co C i).map k.op) hs
  simp only [op_comp,Functor.map_comp] at hh
  exact mono_of_mono_fac hh.symm

open P202Specs.RelativeCupProduct (TwoSubspaces)
open P202.RelativeCupProduct (cycleOfElement iCycles_cycleOfElement)

lemma sum_lift (T : TwoSubspaces.{u}) (z : Co T.space p C)
    (hl : pull T.leftPair.inclusion z = 0) (hr : pull T.rightPair.inclusion z = 0) :
    ∃ t : SumCo T p C, t.comp (sumCoord T p) = z := by
  obtain ⟨hs,hk,_⟩ := OrdinaryProducts.sumCoordinates T p
  have h : (sumCoord T p).ker ≤ z.ker := by
    rw [hk]
    apply sup_le
    · rintro _ ⟨x,rfl⟩; exact DFunLike.congr_fun hl x
    · rintro _ ⟨x,rfl⟩; exact DFunLike.congr_fun hr x
  exact ⟨(sumCoord T p).liftOfSurjective hs ⟨z,h⟩,
    LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hs h⟩

lemma sum_cycle (T : TwoSubspaces.{u}) (z : Co T.space p C)
    (hl : pull T.leftPair.inclusion z = 0) (hr : pull T.rightPair.inclusion z = 0)
    (hc : ProductSpec.d z = 0) :
    ∃ c : (SC T C).cycles (p : ℤ), sVal T C p c = z := by
  obtain ⟨t,ht⟩ := sum_lift T z hl hr
  have hd : sumD T p t = 0 := by
    apply OrdinaryProducts.sum_ext T (p+1)
    rw [OrdinaryProducts.sumD_coord,ht,hc,LinearMap.zero_comp]
  refine ⟨cycleOfElement ℤ (SC T C) p t hd,?_⟩
  change ((sumCoord T p).lcomp ℤ C) ((SC T C).iCycles _
    (cycleOfElement ℤ _ _ t hd)) = _
  rw [iCycles_cycleOfElement]
  exact ht

lemma sum_primitive (T : TwoSubspaces.{u})
    (c : (SC T C).cycles ((p+1 : ℕ) : ℤ)) (z : Co T.space p C)
    (hl : pull T.leftPair.inclusion z = 0) (hr : pull T.rightPair.inclusion z = 0)
    (hc : ProductSpec.d z = sVal T C (p+1) c) :
    sClass T C (p+1) c = 0 := by
  obtain ⟨t,ht⟩ := sum_lift T z hl hr
  let K := SC T C
  have e : K.toCycles (p : ℤ) ((p+1 : ℕ) : ℤ) t = c := by
    apply OrdinaryProducts.sVal_inj
    change ((sumCoord T (p+1)).lcomp ℤ C) (K.iCycles _ (K.toCycles _ _ t)) = _
    rw [show K.iCycles _ (K.toCycles (p : ℤ) ((p+1 : ℕ) : ℤ) t) =
        K.d (p : ℤ) ((p+1 : ℕ) : ℤ) t from
        congrArg (fun f => f t) (K.toCycles_i (p : ℤ) ((p+1 : ℕ) : ℤ))]
    exact (OrdinaryProducts.sumD_coord T p t).trans (by rw [ht,hc])
  rw [← e]
  exact congrArg (fun f => f t) (K.toCycles_comp_homologyπ (p : ℤ) ((p+1 : ℕ) : ℤ))

lemma detect_exact {P R Q : Pair.{u}} (f : P ⟶ R)
    (h : QuasiIso (pairMapN f))
    (z : Co (productSubspaces R Q).space (p+1) C)
    (hl : pull (productSubspaces R Q).leftPair.inclusion z = 0)
    (hr : pull (productSubspaces R Q).rightPair.inclusion z = 0)
    (hc : ProductSpec.d z = 0)
    (t : Co (productSubspaces P Q).space p C)
    (tl : pull (productSubspaces P Q).leftPair.inclusion t = 0)
    (tr : pull (productSubspaces P Q).rightPair.inclusion t = 0)
    (ht : ProductSpec.d t = pull (productPairMap f (𝟙 Q)).map z) :
    ExactOn {(productSubspaces R Q).left,(productSubspaces R Q).right} z := by
  obtain ⟨c,rfl⟩ := sum_cycle _ z hl hr hc
  apply RelativeLaws.sum_exact OrdinaryProducts.sumCoordinates
  let m := productPairMap f (𝟙 Q)
  let i : ℤ := (p+1 : ℕ)
  apply (ModuleCat.mono_iff_injective ((co C i).map (sumChainMap ℤ m).op)).mp
    (product_mono f h C i)
  rw [map_zero]
  let g := OrdinaryProducts.sumPull m C
  have he : (co C i).map (sumChainMap ℤ m).op (sClass _ C (p+1) c) =
      sClass _ C (p+1) (cyclesMap g i c) :=
    congrArg (fun k => k c) (homologyπ_naturality g i)
  rw [he]
  exact sum_primitive _ _ t tl tr (ht.trans (OrdinaryProducts.sVal_pull m c).symm)

open P202Specs.GoodPairQuotient
open private Ordinary.collapseFactor from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary

lemma quotient_quasi (D : P202Specs.GoodPairQuotient.Data.{u}) :
    QuasiIso (pairMapN (quotientPairMap D.pair)) := by
  rw [quasiIso_iff]
  intro n
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    (P202.GoodPairQuotient.relative_quotient_isIso_conditional
      P202.Excision.isomorphism P202.Excision.naturality ℤ D n)

abbrev coneStep (p : ℕ) :=
  Ordinary.collapseMap (BasedMap.id (S.{u} p)) ≫ pointed (Linearize.sphereStep p)

lemma cone_quasi (p : ℕ) : QuasiIso (pairMapN (coneStep.{u} p)) := by
  let X := S.{u} p
  let f := BasedMap.id X
  obtain ⟨C⟩ := Linearize.sphere_cells.{u} p
  obtain ⟨D,hD⟩ := Ordinary.coneGood f C
  have h := quotient_quasi D
  rw [hD] at h
  obtain ⟨e,he⟩ := Ordinary.collapseFactor f
  let F := relativeFunctor (chainFunctor ℤ ℤ)
  let g := pointed (Linearize.sphereStep.{u} p)
  have hg : IsIso g := by
    refine ⟨pointed (Linearize.unstep p),?_,?_⟩
    · apply PairMap.ext
      apply TopCat.ext
      exact fun x => (Linearize.sphereHomeo p).symm_apply_apply x
    · apply PairMap.ext
      apply TopCat.ext
      exact fun x => (Linearize.sphereHomeo p).apply_symm_apply x
  change QuasiIso (F.map (Ordinary.collapseMap f ≫ g))
  rw [← he,F.map_comp,F.map_comp]
  change QuasiIso (F.map (quotientPairMap (Ordinary.imagePair f))) at h
  infer_instance

section Extension
variable {U V : TopCat.{u}}

lemma post_inj (f : U ⟶ V) (hf : Function.Injective f) :
    Function.Injective (postSimplex f p) := by
  intro x y h
  apply (simplexEquiv U p).injective
  apply ContinuousMap.ext
  intro t
  apply hf
  have e := congrArg (simplexEquiv V p) h
  unfold postSimplex at e
  rw [P202.SingularChains.simplexEquiv_postcomp,P202.SingularChains.simplexEquiv_postcomp] at e
  exact DFunLike.congr_fun e t

lemma extend_cochain (f : U ⟶ V) (hf : Function.Injective f) (W : Set V)
    (a : Co U p A) (ha : pull (Pair.mk U (f ⁻¹' W)).inclusion a = 0) :
    ∃ b : Co V p A, pull f b = a ∧ pull (Pair.mk V W).inclusion b = 0 := by
  classical
  let g := postSimplex f p
  let val := fun s => a (Finsupp.single s 1)
  let F := Function.extend g val (fun _ => 0)
  let b : Co V p A := (Finsupp.basisSingleOne : Module.Basis _ ℤ
    (P202Specs.SingularChains.Chains ℤ V p)).constr ℤ F
  have eb (s : Simplex V p) : b (Finsupp.single s 1) = F s := by
    simpa only [Finsupp.coe_basisSingleOne] using
      (Finsupp.basisSingleOne : Module.Basis _ ℤ
        (P202Specs.SingularChains.Chains ℤ V p)).constr_basis ℤ F s
  have eg (s : Simplex U p) : F (g s) = val s := (post_inj f hf).extend_apply _ _ _
  refine ⟨b,?_,?_⟩
  · apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (P202Specs.SingularChains.Chains ℤ U p)).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,RelativeLaws.pull_single,eb]
    exact eg s
  let P := Pair.mk V W
  let Q := Pair.mk U (f ⁻¹' W)
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (P202Specs.SingularChains.Chains ℤ P.sub p)).ext
  intro s
  rw [Finsupp.coe_basisSingleOne,RelativeLaws.pull_single,eb,LinearMap.zero_apply]
  by_cases h : ∃ x, g x = postSimplex P.inclusion p s
  · obtain ⟨x,hx⟩ := h
    have he := congrArg (simplexEquiv V p) hx
    unfold g postSimplex at he
    rw [P202.SingularChains.simplexEquiv_postcomp,P202.SingularChains.simplexEquiv_postcomp] at he
    have hm (t) : simplexEquiv U p x t ∈ Q.subspace := by
      change f (simplexEquiv U p x t) ∈ W
      have h' : f (simplexEquiv U p x t) = (simplexEquiv P.sub p s t).val :=
        DFunLike.congr_fun he t
      rw [h']
      exact (simplexEquiv P.sub p s t).property
    let y := (simplexEquiv Q.sub p).symm
      (⟨fun t => ⟨simplexEquiv U p x t,hm t⟩,
        (simplexEquiv U p x).continuous.subtype_mk _⟩)
    have hy : postSimplex Q.inclusion p y = x := by
      apply (simplexEquiv U p).injective
      refine (P202.SingularChains.simplexEquiv_postcomp Q.inclusion p y).trans ?_
      unfold y
      rw [Equiv.apply_symm_apply]
      rfl
    rw [← hx,eg]
    unfold val
    rw [← hy,← RelativeLaws.pull_single]
    exact DFunLike.congr_fun ha _
  · exact Function.extend_apply' _ _ _ h

end Extension

lemma correct_primitive {U V : TopCat.{u}} (f : U ⟶ V) (hf : Function.Injective f)
    (W : Set V) (L : Set U) (z : Co V p A)
    (hz : pull (Pair.mk V W).inclusion z = 0)
    (he : ExactOn {L,f ⁻¹' W} (pull f z)) :
    ∃ t : Co V p A, pull f t = 0 ∧ pull (Pair.mk V W).inclusion t = 0 ∧
      ProductSpec.d t = ProductSpec.d z := by
  cases p with
  | zero => exact ⟨z,he.1 rfl,hz,rfl⟩
  | succ p =>
    obtain ⟨a,ha,da⟩ := he.2 p rfl
    change ProductSpec.d a = pull f z at da
    obtain ⟨b,hb,hw⟩ := extend_cochain f hf W a (ha _ (by simp))
    refine ⟨z - ProductSpec.d b,?_,?_,?_⟩
    · change pull f z - pull f (ProductSpec.d b) = 0
      rw [← RelativeLaws.d_pull,hb,da,sub_self]
    · let i := (Pair.mk V W).inclusion
      change pull i z - pull i (ProductSpec.d b) = 0
      rw [← RelativeLaws.d_pull,hz,hw]
      simp [ProductSpec.d]
    · apply LinearMap.ext
      intro x
      change z _ - b (RelativeLaws.der V p (RelativeLaws.der V (p+1) x)) = _
      rw [RelativeLaws.der_der,map_zero,sub_zero]
      rfl

lemma pull_range_zero {U V : TopCat.{u}} (f : U ⟶ V) (hf : Topology.IsEmbedding f)
    (L : Set V) (hL : Set.range f = L) (z : Co V p A) (h : pull f z = 0) :
    pull (Pair.mk V L).inclusion z = 0 := by
  subst L
  let e := hf.toHomeomorph
  let g := TopCat.ofHom (X := Set.range f) (Y := U) ⟨e.symm,e.symm.continuous⟩
  have he : (Pair.mk V (Set.range f)).inclusion = g ≫ f := by
    apply TopCat.ext
    intro x
    exact congrArg Subtype.val (e.apply_symm_apply x).symm
  rw [he,← RelativeLaws.pull_comp,h]
  rfl

lemma cone_detect {P R Q : Pair.{u}} {U : TopCat.{u}} (f : P ⟶ R)
    (h : QuasiIso (pairMapN f))
    (i : U ⟶ (productSubspaces P Q).space) (hi : Topology.IsEmbedding i)
    (hrange : Set.range i = (productSubspaces P Q).left)
    (L : Set U)
    (z : Co (productSubspaces R Q).space (p+1) C)
    (hl : pull (productSubspaces R Q).leftPair.inclusion z = 0)
    (hr : pull (productSubspaces R Q).rightPair.inclusion z = 0)
    (hc : ProductSpec.d z = 0)
    (t : Co (productSubspaces P Q).space p C)
    (tr : pull (productSubspaces P Q).rightPair.inclusion t = 0)
    (ht : ProductSpec.d t = pull (productPairMap f (𝟙 Q)).map z)
    (hb : ExactOn {L,i ⁻¹' (productSubspaces P Q).right} (pull i t)) :
    ExactOn {(productSubspaces R Q).left,(productSubspaces R Q).right} z := by
  obtain ⟨t',ht',hr',hd⟩ := correct_primitive i hi.injective _ L t tr hb
  exact detect_exact f h z hl hr hc t' (pull_range_zero i hi _ hrange t' ht')
    hr' (hd.trans ht)

lemma relVal_map {P Q : Pair.{u}} (f : P ⟶ Q) (a : (RC Q A).X (p : ℤ)) :
    relVal P A p ((relPull f A).f (p : ℤ) a) = pull f.map (relVal Q A p a) := by
  have he := projection_map sing f
  apply LinearMap.ext
  intro x
  let i := (p : ℤ)
  let l : (complex ℤ ℤ P.space).X p ⟶ (sing.obj P.space).X i :=
    (ordinaryNonnegativeIso ℤ ℤ P.space p).inv
  have h := congrArg (fun k => k.f i) he
  simp only [comp_f] at h
  apply congrArg (show (Chains.integralChains Q).X i →ₗ[ℤ] A from a)
  change (l ≫ (projection sing P).f i ≫ (relativeMap sing f).f i) x =
    ((chainMap ℤ ℤ f.map).f p ≫ (ordinaryNonnegativeIso ℤ ℤ Q.space p).inv ≫
      (projection sing Q).f i) x
  rw [h,← Category.assoc]
  unfold l i
  erw [P202.ThomClass.ordinaryNonnegativeIso_inv_natural,Category.assoc]

lemma pull_vanish {P Q : Pair.{u}} (f : P ⟶ Q) (a : (RC Q A).X (p : ℤ)) :
    pull P.inclusion (pull f.map (relVal _ A p a)) = 0 := by
  rw [← relVal_map]
  exact OrdinaryProducts.rel_restrict _ _

lemma cross_axes (P Q : Pair.{u}) (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC P A).X (p : ℤ)) (b : (RC Q B).X (q : ℤ)) {n : ℕ} (h : p+q=n) :
    let v := cross m h (relVal _ A p a) (relVal _ B q b)
    pull (productSubspaces P Q).leftPair.inclusion v = 0 ∧
    pull (productSubspaces P Q).rightPair.inclusion v = 0 := by
  dsimp only
  rw [RelativeLaws.cross_cup,RelativeLaws.cup_pull,RelativeLaws.cup_pull]
  have l := pull_vanish (fstPairMap P Q) a
  have r := pull_vanish (sndPairMap P Q) b
  erw [l,r]
  simp [cup,cross,pull]

abbrev botMap (p : ℕ) := pointed (coneInclusion (BasedMap.id (S.{u} p)))

lemma letter_lift {ι : Family.{u}} (h : SuspensionLaw ι)
    (a : A) (f : BasedMap (S p) (K A p)) (g : BasedMap (S (p+1)) (K A (p+1)))
    (hf : IsLetter a f) (hg : IsLetter a g)
    (x : (RC (pt (S.{u} p)) A).cycles (p : ℤ))
    (y : (RC (pt (S.{u} (p+1))) A).cycles ((p+1 : ℕ) : ℤ))
    (hx : rClass _ A p x = ev ι f) (hy : rClass _ A (p+1) y = ev ι g) :
    ∃ t : (RC (pt (cone (S.{u} p))) A).X (p : ℤ),
      pull (botMap p).map (relVal _ A p t) = rVal _ A p x ∧
      ProductSpec.d (relVal _ A p t) = pull (coneStep p).map (rVal _ A (p+1) y) := by
  have hs := step_letter h a f g hf hg
  rw [← hx,← hy] at hs
  unfold pullH at hs
  rw [RelativeLaws.rClass_pull] at hs
  obtain ⟨b,t,hb,ht,hd⟩ := cone_lift x _ hs
  have he : b = Cofiber.boundary (BasedMap.id (S p)) := by
    apply BasedMap.ext
    intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨s,x⟩
      · exact hb.1 x
      · exact hb.2 s x
  subst b
  refine ⟨t,?_,?_⟩
  · rw [← relVal_map]
    exact congrArg (relVal _ A p) ht
  · rw [← OrdinaryProducts.rel_d]
    erw [hd,relVal_map]
    change pull _ (rVal _ A (p+1) (cyclesMap (relPull (pointed (Linearize.sphereStep p)) A) ((p+1 : ℕ) : ℤ) y)) = _
    rw [RelativeLaws.rVal_pull,RelativeLaws.pull_comp]
    rfl


section Differences
variable {U V W U' W' : TopCat.{u}} {n : ℕ}

def gap (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (e : p+q=n) (j : productSpace U V ⟶ W)
    (a : Co U p A) (b : Co V q B) (c : Co W n C) : Co (productSpace U V) n C :=
  pull j c - cross m e a b

lemma gap_pull (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (e : p+q=n) (j : productSpace U V ⟶ W)
    (a : Co U p A) (b : Co V q B) (c : Co W n C)
    (f : U' ⟶ U) (k : productSpace U' V ⟶ W') (r : W' ⟶ W)
    (he : productMap f (𝟙 V) ≫ j = k ≫ r) :
    pull (productMap f (𝟙 V)) (gap m e j a b c) =
      gap m e k (pull f a) b (pull r c) := by
  subst n
  unfold gap pull
  rw [LinearMap.sub_comp]
  change pull (productMap f (𝟙 V)) (pull j c) - pull (productMap f (𝟙 V)) (cross m rfl a b) =
    pull k (pull r c) - cross m rfl (pull f a) b
  rw [RelativeLaws.pull_comp,he,RelativeLaws.pull_comp,OrdinaryProducts.natural,
    OrdinaryProducts.pull_id]

lemma gap_d (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (j : productSpace U V ⟶ W)
    (a : Co U p A) (b : Co V q B) (c : Co W (p+q) C) (hb : ProductSpec.d b = 0) :
    ProductSpec.d (gap m rfl j a b c) =
      gap m (Nat.succ_add p q) j (ProductSpec.d a) b (ProductSpec.d c) := by
  unfold gap
  change ProductSpec.d (pull j c) - ProductSpec.d (cross m rfl a b) = _
  rw [RelativeLaws.d_pull,OrdinaryProducts.leibniz,hb]
  simp [cross]

lemma gap_closed (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (e : p+q=n) (j : productSpace U V ⟶ W)
    (a : Co U p A) (b : Co V q B) (c : Co W n C)
    (ha : ProductSpec.d a = 0) (hb : ProductSpec.d b = 0) (hc : ProductSpec.d c = 0) :
    ProductSpec.d (gap m e j a b c) = 0 := by
  subst n
  rw [gap_d m j a b c hb,ha,hc]
  simp [gap,pull,cross]

lemma gap_axes {P Q R : Pair.{u}} (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (e : p+q=n)
    (j : boxPair P Q ⟶ R)
    (a : (RC P A).X (p : ℤ)) (b : (RC Q B).X (q : ℤ)) (c : (RC R C).X (n : ℤ)) :
    let z := gap m e j.map (relVal _ A p a) (relVal _ B q b) (relVal _ C n c)
    pull (productSubspaces P Q).leftPair.inclusion z = 0 ∧
    pull (productSubspaces P Q).rightPair.inclusion z = 0 := by
  have h := pull_vanish j c
  have l := RelativeLaws.restrict_smaller (show (productSubspaces P Q).left ⊆ (boxPair P Q).subspace from fun _ h => Or.inl h) h
  have r := RelativeLaws.restrict_smaller (show (productSubspaces P Q).right ⊆ (boxPair P Q).subspace from fun _ h => Or.inr h) h
  obtain ⟨x,y⟩ := cross_axes P Q m a b e
  dsimp only [gap]
  constructor
  · exact (congrArg₂ (· - ·) l x).trans (sub_self _)
  · exact (congrArg₂ (· - ·) r y).trans (sub_self _)

end Differences

abbrev higherJoin (p q : ℕ) :=
  joinPair.{u} (p+1) q ≫ pointed (castSphere (Nat.succ_add p q))

lemma upper_square (p q : ℕ) :
    productMap (coneStep.{u} p).map (𝟙 (S.{u} q).space) ≫ (higherJoin p q).map =
      (coneJoinPair p q).map ≫ (coneStep (p+q)).map := by
  apply TopCat.ext
  rintro ⟨x,y⟩
  change castSphere (Nat.succ_add p q) (join ((coneStep p).map x) y) = _
  rw [castSphere_apply]
  exact coneJoin_boundary (Ordinary.coneBoundary _) (Ordinary.coneBoundary _) x y

abbrev bottom (p q : ℕ) := productMap (botMap.{u} p).map (𝟙 (S.{u} q).space)

lemma bottom_embed (p q : ℕ) : Topology.IsEmbedding (bottom.{u} p q) := by
  have : T2Space (S.{u} p) := inferInstanceAs (T2Space (ULift.{u} (J 0 p)))
  exact (Ordinary.coneClosed (BasedMap.id (S.{u} p))).isEmbedding.prodMap
    (Topology.IsEmbedding.id (X := S.{u} q))

lemma bottom_range (p q : ℕ) : Set.range (bottom.{u} p q) =
    (productSubspaces (Ordinary.imagePair (BasedMap.id (S p))) (pt (S q))).left := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,hx⟩
    exact ⟨(x,z.2),Prod.ext hx rfl⟩

lemma lower_square (p q : ℕ) :
    bottom.{u} p q ≫ (coneJoinPair p q).map = (joinPair p q).map ≫ (botMap (p+q)).map :=
  TopCat.ext fun z => coneJoin_bottom z.1 z.2

abbrev axes (p q : ℕ) := productSubspaces (pt (S.{u} p)) (pt (S.{u} q))

lemma propagate (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    (a : (RC (pt (S.{u} p)) A).cycles (p : ℤ))
    (b : (RC (pt (S.{u} q)) B).cycles (q : ℤ))
    (c : (RC (pt (S.{u} (p+q))) C).cycles ((p+q : ℕ) : ℤ))
    (a' : (RC (pt (S.{u} (p+1))) A).cycles ((p+1 : ℕ) : ℤ))
    (c' : (RC (pt (S.{u} (p+q+1))) C).cycles ((p+q+1 : ℕ) : ℤ))
    (t : (RC (pt (cone (S.{u} p))) A).X (p : ℤ))
    (w : (RC (pt (cone (S.{u} (p+q)))) C).X ((p+q : ℕ) : ℤ))
    (ta : pull (botMap p).map (relVal _ A p t) = rVal _ A p a)
    (dt : ProductSpec.d (relVal _ A p t) = pull (coneStep p).map (rVal _ A (p+1) a'))
    (wc : pull (botMap (p+q)).map (relVal _ C (p+q) w) = rVal _ C (p+q) c)
    (dw : ProductSpec.d (relVal _ C (p+q) w) = pull (coneStep (p+q)).map (rVal _ C (p+q+1) c'))
    (h : ExactOn {(axes p q).left,(axes p q).right}
      (gap m rfl (joinPair p q).map (rVal _ A p a) (rVal _ B q b) (rVal _ C (p+q) c))) :
    ExactOn {(axes (p+1) q).left,(axes (p+1) q).right}
      (gap m (Nat.succ_add p q) (higherJoin p q).map
        (rVal _ A (p+1) a') (rVal _ B q b) (rVal _ C (p+q+1) c')) := by
  let D := gap m rfl (coneJoinPair p q).map (relVal _ A p t) (rVal _ B q b) (relVal _ C (p+q) w)
  have h₁ := gap_axes m (Nat.succ_add p q) (higherJoin p q)
    ((RC _ A).iCycles _ a') ((RC _ B).iCycles _ b) ((RC _ C).iCycles _ c')
  have h₂ := gap_axes m rfl (coneJoinPair p q) t ((RC _ B).iCycles _ b) w
  refine cone_detect (Q := pt (S q)) (coneStep p) (cone_quasi p) (bottom p q)
    (bottom_embed p q) (bottom_range p q) (axes p q).left _ h₁.1 h₁.2
    (gap_closed _ _ _ _ _ _ (RelativeLaws.closed _ a') (RelativeLaws.closed _ b)
      (RelativeLaws.closed _ c')) D h₂.2 ?_ ?_
  · have e := gap_pull m (Nat.succ_add p q) (higherJoin p q).map
      (rVal _ A (p+1) a') (rVal _ B q b) (rVal _ C (p+q+1) c')
      (coneStep p).map (coneJoinPair p q).map (coneStep (p+q)).map (upper_square p q)
    rw [← dt,← dw] at e
    exact (gap_d _ _ _ _ _ (RelativeLaws.closed _ b)).trans e.symm
  · have e := gap_pull m rfl (coneJoinPair p q).map (relVal _ A p t) (rVal _ B q b)
      (relVal _ C (p+q) w) (botMap p).map (joinPair p q).map (botMap (p+q)).map
      (lower_square p q)
    rw [ta,wc] at e
    change ExactOn {(axes p q).left,(axes p q).right} (pull (bottom p q) D)
    change pull (bottom p q) D = _ at e
    rwa [e]

lemma join_of_gap {ι : Family.{u}} (m : A →ₗ[ℤ] B →ₗ[ℤ] C)
    {n : ℕ} (e : p+q=n)
    (h : ∀ (a : A) (b : B) (f : BasedMap (S p) (K A p)) (g : BasedMap (S q) (K B q))
      (l : BasedMap (S n) (K C n)),
      IsLetter a f → IsLetter b g → IsLetter (m a b) l →
      ∃ (u : (RC (pt (S.{u} p)) A).cycles (p : ℤ))
        (v : (RC (pt (S.{u} q)) B).cycles (q : ℤ))
        (w : (RC (pt (S.{u} n)) C).cycles (n : ℤ)),
        rClass _ A p u = ev ι f ∧ rClass _ B q v = ev ι g ∧ rClass _ C n w = ev ι l ∧
        ExactOn {(axes p q).left,(axes p q).right}
          (gap m e (joinPair p q ≫ pointed (castSphere e)).map
            (rVal _ A p u) (rVal _ B q v) (rVal _ C n w))) : JoinLaw ι m p q := by
  subst n
  intro a b f g l hf hg hl
  obtain ⟨u,v,w,hu,hv,hw,he⟩ := h a b f g l hf hg hl
  refine ⟨u,v,w,hu,hv,hw,?_⟩
  erw [RelativeLaws.rVal_pull (joinPair p q) w]
  exact he

lemma join_succ {ι : Family.{u}} (hs : SuspensionLaw ι)
    {m : A →ₗ[ℤ] B →ₗ[ℤ] C} (h : JoinLaw ι m p q) : JoinLaw ι m (p+1) q := by
  apply join_of_gap m (Nat.succ_add p q)
  intro a b f' g l' hf' hg hl'
  obtain ⟨f,hf⟩ := EMLetters.exists_letter A p a
  obtain ⟨l,hl⟩ := EMLetters.exists_letter C (p+q) (m a b)
  obtain ⟨u,v,w,hu,hv,hw,e⟩ := h a b f g l hf hg hl
  obtain ⟨u',hu'⟩ := RelativeLaws.reps _ A (p+1) (ev ι f')
  obtain ⟨w',hw'⟩ := RelativeLaws.reps _ C (p+q+1) (ev ι l')
  obtain ⟨t,ht,dt⟩ := letter_lift hs a f f' hf hf' u u' hu hu'
  obtain ⟨r,hr,dr⟩ := letter_lift hs (m a b) l l' hl hl' w w' hw hw'
  refine ⟨u',v,w',hu',hv,hw',propagate m u v w u' w' t r ht dt hr dr ?_⟩
  erw [RelativeLaws.rVal_pull (joinPair p q) w] at e
  exact e

theorem universal : EMExternalSpec.universal.{u} := by
  intro ι h _ hc hs A B C _ _ _ m p q F hF
  exact of_join_step h hc m q (fun _ => join_succ hs) F hF

end IndexGeometry.TOP05.EMExternal

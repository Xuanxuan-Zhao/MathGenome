import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LocalizationFiltration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PushoutProduct

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.StrictBordismLocalization
open OrthogonalSpec ConvolutionSpec IndexGeometry.TOP05.Sequential StructuredBordismSpec
set_option backward.isDefEq.respectTransparency false

/-- A division operator is only needed one stage at a time. -/
theorem divideColimit (D : ℕ ⥤ AddCommGrpCat.{0}) (q : ℕ)
    (h : ∀ n, ∃ f : D.obj n →+ D.obj (n+1),
      ∀ x, q • f x = D.map (homOfLE (Nat.le_succ n)) x) :
    Function.Bijective (fun x : ↥(colimit D) => q • x) := by
  constructor
  · apply (injective_iff_map_eq_zero (q • AddMonoidHom.id ↥(colimit D))).mpr
    intro x hx
    change q • x = 0 at hx
    obtain ⟨n,y,rfl⟩ := Concrete.colimit_exists_rep D x
    rw [← map_nsmul, ← map_zero (colimit.ι D n).hom] at hx
    obtain ⟨m,u,v,e⟩ := Concrete.colimit_exists_of_rep_eq D _ _ hx
    rw [map_nsmul,map_zero] at e
    obtain ⟨f,hf⟩ := h m
    have z := congrArg f e
    rw [map_nsmul,map_zero,hf] at z
    have w := ConcreteCategory.congr_hom (colimit.w D (u ≫ homOfLE (Nat.le_succ m))) y
    rw [Functor.map_comp,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,z,map_zero] at w
    exact w.symm
  · intro x
    obtain ⟨n,y,rfl⟩ := Concrete.colimit_exists_rep D x
    obtain ⟨f,hf⟩ := h n
    refine ⟨colimit.ι D (n+1) (f y),?_⟩
    dsimp only
    rw [← map_nsmul,hf]
    exact ConcreteCategory.congr_hom (colimit.w D _) y

open IndexGeometry.TOP05.Convolution (pairing postPair jext sUnit ofReal joinZero decomp sends)
open PushoutProduct (unrotate rotate rotateCircle consDecomp rotS unrotS)
open StableModel.Cubes (advance cl clNext pathIff cubesCont evalCont)
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

variable {R : Sp.{0}} (P : Pairing R R R) {n k : ℕ}

def act (x : R.val.level n) (y : R.val.level 1) : R.val.level (n+1) :=
  R.val.act (unrotate n 0) (P.pair n 1 x y)

lemma actCont {Z : Type} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{0} Z]
    {x : Z → R.val.level n} {y : Z → R.val.level 1} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => act P (x z) (y z)) :=
  (PushoutProduct.actMap R (unrotate n 0)).hom.continuous.comp ((P.cont n 1).comp
    (@intoK.{0} Z (R.val.level n × R.val.level 1) _ instTopologicalSpaceProd _ _ (hx.prodMk hy)))

lemma actCircle (e : R.val.level 0) (he : ∀ n x, P.pair n 0 x e = x)
    (x : R.val.level n) (t : I) :
    act P x (R.val.act (circle 0 t) e) = R.val.act (circle n t) x := by
  have h := P.nat (unit n) (circle 0 t) x e
  rw [R.property.identity,he,← rotateCircle,R.property.composition] at h
  have r : compose (unrotate n 0) (rotate n 0) = unit (n+1) := by
    apply jext
    intro z
    obtain ⟨a,w,rfl⟩ := consDecomp z
    obtain ⟨x,y,rfl⟩ := decomp (a := n) (b := 0) w
    exact ⟨_,(rotS a x y).comp (unrotS a x y),sUnit _⟩
  unfold act
  rw [h,← R.property.composition,r,R.property.identity]
  rfl

abbrev Lp (R : Sp.{0}) := CubicalLoop 1 (R.val.level 1)

def extend (a : CubicalLoop k (R.val.level n)) (b : Lp R) :
    CubicalLoop (k+1) (R.val.level (n+1)) :=
  ⟨⟨fun w => act P (a (Fin.init w)) (b (fun _ => w (Fin.last k))),
    actCont P (a.1.continuous.comp (continuous_init k))
      (b.1.continuous.comp (continuous_pi fun _ => continuous_apply _))⟩, by
    rintro w ⟨i,hi⟩
    change act P (a (Fin.init w)) (b (fun _ => w (Fin.last k))) = _
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩|rfl
    · unfold act
      rw [GenLoop.boundary a _ ⟨j,hi⟩,P.left,R.property.based]
    · unfold act
      rw [GenLoop.boundary b (fun _ => w (Fin.last k)) ⟨0,hi⟩,P.right,R.property.based]⟩

lemma extendHom {a a' : CubicalLoop k (R.val.level n)} {b b' : Lp R}
    (ha : GenLoop.Homotopic a a') (hb : GenLoop.Homotopic b b') :
    GenLoop.Homotopic (extend P a b) (extend P a' b') := by
  obtain ⟨u⟩ := pathIff.mp ha
  obtain ⟨v⟩ := pathIff.mp hb
  apply pathIff.mpr
  refine ⟨{ toFun := fun t => extend P (u t) (v t)
            source' := by rw [u.source,v.source]
            target' := by rw [u.target,v.target]
            continuous_toFun := ?_ }⟩
  apply cubesCont
  exact actCont P (evalCont (u.continuous.comp continuous_fst)
    ((continuous_init k).comp continuous_snd)) (evalCont (v.continuous.comp continuous_fst)
      (continuous_pi fun _ => (continuous_apply (Fin.last k)).comp continuous_snd))

lemma transFirst (a a' : CubicalLoop k (R.val.level n)) (b : Lp R) (i : Fin k) :
    extend P (GenLoop.transAt i a a') b =
      GenLoop.transAt i.castSucc (extend P a b) (extend P a' b) := by
  apply GenLoop.ext
  intro w
  by_cases h : (w i.castSucc : ℝ) ≤ (2 : ℝ)⁻¹ <;>
    simp [extend,GenLoop.transAt,GenLoop.copy,Fin.init_update_castSucc,Fin.init,h,
      Ne.symm (Fin.castSucc_ne_last i)]

lemma transLast (a : CubicalLoop k (R.val.level n)) (b c : Lp R) :
    extend P a (GenLoop.transAt 0 b c) =
      GenLoop.transAt (Fin.last k) (extend P a b) (extend P a c) := by
  apply GenLoop.ext
  intro w
  have upd (t : I) : Function.update (fun _ : Fin 1 => w (Fin.last k)) 0 t =
      fun _ => t := by funext i; rw [Subsingleton.elim i 0,Function.update_self]
  by_cases h : (w (Fin.last k) : ℝ) ≤ (2 : ℝ)⁻¹ <;>
    simp [extend,GenLoop.transAt,GenLoop.copy,h,upd]

abbrev Stage (R : Sp.{0}) (j : ℤ) (m : ℕ) :=
  (stablePiDiagram (restrict R).obj j).obj m

abbrev C (R : Sp.{0}) (j : ℤ) (m : ℕ) := Loop (restrict R) j m

def sc (R : Sp.{0}) (j : ℤ) (m : ℕ) (a : C R j m) : Stage R j m := Quotient.mk' a

def operator (j : ℤ) (m : ℕ) (b : Lp R) : Stage R j m →+ Stage R j (m+1) :=
  AddMonoidHom.mk' (Quotient.map (fun a : C R j m => extend P a b)
    (fun _ _ h => extendHom P h (Setoid.refl b))) (by
    rintro ⟨a⟩ ⟨a'⟩
    have e : sc R j m a + sc R j m a' =
        Quotient.mk' (GenLoop.transAt 0 a' a) := HomotopyGroup.mul_spec
    refine (congrArg (Quotient.map (fun a : C R j m => extend P a b)
      (fun _ _ h => extendHom P h (Setoid.refl b))) e).trans ?_
    change (Quotient.mk' (extend P (GenLoop.transAt 0 a' a) b) : Stage R j (m+1)) = _
    rw [transFirst]
    exact (HomotopyGroup.mul_spec (p := extend P a b) (q := extend P a' b)
      (i := (0 : Fin (degree j m)).castSucc)).symm)

lemma copies_apply (j : ℤ) (m : ℕ) (b : Lp R) (q : ℕ) (a : C R j m) :
    (Quotient.mk' (extend P a (copies b q)) : Stage R j (m+1)) =
      q • operator P j m b (Quotient.mk' a) := by
  induction q with
  | zero =>
    rw [zero_smul]
    have hc : extend P a (copies b 0) = GenLoop.const := by
      apply GenLoop.ext
      intro w
      change R.val.act _ (P.pair _ _ _ (R.val.level 1).point) = _
      rw [P.right,R.property.based]
      rfl
    rw [hc]
    rfl
  | succ q ih =>
    rw [copies,transLast,succ_nsmul,← ih]
    exact (HomotopyGroup.mul_spec (p := extend P a (copies b q)) (q := extend P a b)
      (i := Fin.last (degree j m))).symm

theorem divideStable (e : R.val.level 0) (he : ∀ n x, P.pair n 0 x e = x)
    (q : ℕ) (b : Lp R) (hb : GenLoop.Homotopic (copies b q) (circleLoop e)) (j : ℤ) :
    Function.Bijective (fun x : G (restrict R) j => q • x) := by
  apply divideColimit (stablePiDiagram (restrict R).obj j) q
  intro m
  refine ⟨operator P j m b,?_⟩
  rintro ⟨a⟩
  change q • operator P j m b (Quotient.mk' a) =
    (stablePiDiagram (restrict R).obj j).map _ (cl (E := (restrict R).obj) (j := j) (m := m) a)
  rw [← copies_apply,clNext]
  have eq : extend P a (circleLoop e) = advance (restrict R).obj (tailStart j + m) a := by
    apply GenLoop.ext
    intro w
    exact actCircle P e he (a (Fin.init w)) (w (Fin.last (degree j m)))
  unfold cl
  apply Quotient.sound
  exact eq ▸ (show GenLoop.Homotopic (extend P a (copies b q)) (extend P a (circleLoop e)) from
    extendHom P (Setoid.refl a) hb)

variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    [MonObj R]

theorem localGroups (h : Coherent d s) (q : ℕ) (b : Lp R)
    (hb : GenLoop.Homotopic (copies b q) (circleLoop (generator s R))) (j : ℤ) :
    Function.Bijective (fun x : G (restrict R) j => q • x) := by
  let m : Map (R ⊗ R) R := MonObj.mul (X := R)
  let u : Map (𝟙_ Sp.{0}) R := MonObj.one (X := R)
  apply divideStable (postPair (pairing (d R R)) m) (generator s R) _ q b hb j
  intro n x
  obtain ⟨l,r,hr,hu⟩ := h.2.2.2.2.2.1 n
  have er : r = unit n := by
    apply jext
    intro v
    have ev := ofReal (hr v).2
    have e : joinV v (0 : V 0) = v := joinZero _ _
    rw [e] at ev
    exact ⟨_,ev,sUnit _⟩
  have t := h.2.2.1 R _ R R (show Map R R from 𝟙 R) u n 0 x (s 0 ⟨unit 0⟩)
  have eq := MonObj.mul_one R
  rw [← id_tensorHom] at eq
  change m.level _ ((d R R).p n 0 ((show Map R R from 𝟙 R).level n x)
    (u.level 0 (s 0 ⟨unit 0⟩))) = x
  rw [← t]
  change (show Map _ _ from (𝟙 R ⊗ₘ MonObj.one (X := R)) ≫ MonObj.mul).level _
    ((d R _).p n 0 x (s 0 ⟨unit 0⟩)) = x
  rw [eq,(hu R x).2,er,R.property.identity]

/-- Algebraic condition on an attachment before imposing locality. -/
structure AwayEquiv (S : Submonoid ℤ) {M N : AddCommGrpCat.{0}} (f : M ⟶ N) : Prop where
  kernel : ∀ x, f x = 0 → ∃ z : S, z.val • x = 0
  image : ∀ y, ∃ z : S, ∃ x, f x = z.val • y

theorem localizationOfRoots (h : Coherent d s) {p : ℕ} {hp : p.Prime}
    {A : Sp.{0}} (k : A ⟶ R)
    (roots : ∀ q : ℕ, (q : ℤ) ∈ LocalizationSpec.away p hp →
      ∃ b : Lp R, GenLoop.Homotopic (copies b q) (circleLoop (generator s R)))
    (equiv : ∀ j : ℤ, AwayEquiv (LocalizationSpec.away p hp)
      ((stableGroupFunctor j).map (restriction.map k))) (j : ℤ) :
    IsLocalizedModule (LocalizationSpec.away p hp)
      (((stableGroupFunctor j).map (restriction.map k)).hom.toIntLinearMap) where
  map_units z := by
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun x : G (restrict R) j => z.val • x)
    have hz : (z.val.natAbs : ℤ) ∈ LocalizationSpec.away p hp := by
      change ¬ (p : ℤ) ∣ _
      simpa using (show ¬ (p : ℤ) ∣ z.val from z.property)
    obtain ⟨b,hb⟩ := roots _ hz
    have a := localGroups h _ b hb j
    rcases Int.natAbs_eq z.val with e|e
    · rw [e]
      simp only [natCast_zsmul]
      exact a
    · rw [e]
      simp only [neg_smul,natCast_zsmul]
      exact neg_bijective.comp a
  surj y := by
    obtain ⟨z,x,e⟩ := (equiv j).image y
    exact ⟨(x,z),e.symm⟩
  exists_of_eq := by
    intro x y e
    obtain ⟨z,hz⟩ := (equiv j).kernel (x-y) (by rw [map_sub,sub_eq_zero]; exact e)
    rw [smul_sub,sub_eq_zero] at hz
    exact ⟨z,hz⟩

variable {S : Submonoid ℤ}
section
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]

theorem AwayEquiv.comp {U V W : AddCommGrpCat.{0}} {f : U ⟶ V} {g : V ⟶ W}
    (a : AwayEquiv S f) (b : AwayEquiv S g) : AwayEquiv S (f ≫ g) where
  kernel x h := by
    obtain ⟨s,hs⟩ := b.kernel (f x) h
    obtain ⟨t,ht⟩ := a.kernel (s.val • x) (by rw [map_zsmul,hs])
    exact ⟨t*s,(mul_smul t.val s.val x).trans ht⟩
  image y := by
    obtain ⟨s,x,hx⟩ := b.image y
    obtain ⟨t,w,hw⟩ := a.image x
    refine ⟨t*s,w,?_⟩
    rw [ConcreteCategory.comp_apply,hw,map_zsmul,hx]
    exact (mul_smul t.val s.val y).symm

/-- In a positive free algebra filtration each fixed level is already
attained by a finite stage. No interchange of topological colimits with
homotopy groups is needed if these factorizations are available. -/
theorem finiteStages {X Y : StructuredBordismSpec.Seq} (k : X ⟶ Y) (j : ℤ)
    (h : ∀ m, ∃ (Z : StructuredBordismSpec.Seq) (f : X ⟶ Z) (g : Z ⟶ Y),
      f ≫ g = k ∧ AwayEquiv S ((stableGroupFunctor j).map f) ∧
      Function.Bijective ((stablePiNatTrans g.hom j).app m)) :
    AwayEquiv S ((stableGroupFunctor j).map k) := by
  let D := stablePiDiagram X.obj j
  let E := stablePiDiagram Y.obj j
  constructor
  · intro x hx
    obtain ⟨m,a,rfl⟩ := Concrete.colimit_exists_rep D x
    let t := stablePiNatTrans k.hom j
    change colimMap t (colimit.ι D m a) = 0 at hx
    rw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply,
      ← map_zero (colimit.ι E m).hom] at hx
    obtain ⟨n,u,v,e⟩ := Concrete.colimit_exists_of_rep_eq E _ _ hx
    obtain ⟨Z,f,g,rfl,hf,hg⟩ := h n
    apply hf.kernel
    let w := stablePiNatTrans f.hom j
    have z : w.app n (D.map u a) = 0 := by
      apply hg.1
      rw [map_zero]
      rw [map_zero] at e
      have l := ConcreteCategory.congr_hom (t.naturality u) a
      rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,e] at l
      have comp : t.app n = w.app n ≫ (stablePiNatTrans g.hom j).app n := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        rintro ⟨c⟩
        rfl
      rw [comp,ConcreteCategory.comp_apply] at l
      exact l
    have he := ConcreteCategory.congr_hom (colimit.w D u) a
    rw [ConcreteCategory.comp_apply] at he
    rw [← he]
    change colimMap w (colimit.ι D n _) = _
    rw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply,z,map_zero]
  · intro y
    obtain ⟨m,a,rfl⟩ := Concrete.colimit_exists_rep E y
    obtain ⟨Z,f,g,rfl,hf,hg⟩ := h m
    obtain ⟨z,rfl⟩ := hg.2 a
    obtain ⟨s,x,hx⟩ := hf.image (colimit.ι (stablePiDiagram Z.obj j) m z)
    refine ⟨s,x,?_⟩
    rw [Functor.map_comp,ConcreteCategory.comp_apply,hx,map_zsmul]
    exact congrArg (fun v : G Y j => s.val • v)
      (ConcreteCategory.congr_hom (ι_colimMap (stablePiNatTrans g.hom j) m) z)


end
namespace Attachment
section
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
open JointGeometry.StableExact.Specs

lemma fromLoop_id {X : BasedSpace.{0}} (a : CubicalLoop 1 X) :
    mapLoop (fromLoop a) idLoop = a := by
  apply GenLoop.ext
  intro v
  change a (fun _ => v 0) = a v
  exact congrArg (fun w => a w) (funext fun i => congrArg v (Subsingleton.elim 0 i))

lemma map_copies {X Y : BasedSpace.{0}} (f : BasedMap X Y) (a : CubicalLoop 1 X) (q : ℕ) :
    mapLoop f (copies a q) = copies (mapLoop f a) q := by
  induction q with
  | zero => exact GenLoop.ext _ _ fun _ => f.point_eq
  | succ q ih => rw [copies,copies,mapLoop_transAt,ih]

theorem root (q : ℕ) :
    GenLoop.Homotopic (copies (mapLoop (tip q) idLoop) q) (mapLoop (track q 1) idLoop) := by
  have e : mapLoop (track q 0) idLoop = copies (mapLoop (tip q) idLoop) q := by
    rw [← map_copies,← fromLoop_id (copies idLoop q)]
    exact GenLoop.ext _ _ fun w => Quot.sound (Rel.glue (q := q) (idLoop w))
  rw [← e]
  apply pathIff.mpr
  refine ⟨{ toFun := fun t => mapLoop (track q t) idLoop
            source' := rfl
            target' := rfl
            continuous_toFun := ?_ }⟩
  apply cubesCont
  exact continuous_quot_mk.comp (continuous_inl.comp
    (continuous_fst.prodMk (idLoop.1.continuous.comp continuous_snd)))


open JointGeometry.RelativeExcision.SuspensionPairs (suspension_t2 suspMk_eq_iff suspMk_eq_point_iff)
private def halfTime (t : I) : I :=
  ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

private lemma halfInj : Function.Injective halfTime := by
  intro t u h
  apply Subtype.ext
  exact (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp (congrArg Subtype.val h)

def coordinates (q : ℕ) : C(Y q, suspension K × K) := by
  let f : Raw → suspension K × K := Sum.elim
    (fun p => (suspMk K (halfTime p.1) p.2, degMap q p.2))
    (fun x => ((suspension K).point,x))
  have hf : Continuous f := by
    apply continuous_sum_dom.mpr
    have ht : Continuous halfTime := by unfold halfTime; fun_prop
    exact ⟨((continuous_suspMk K).comp ((ht.comp continuous_fst).prodMk continuous_snd)).prodMk
      ((degMap q).hom.continuous.comp continuous_snd), continuous_const.prodMk continuous_id⟩
  refine ⟨Quot.lift f ?_, continuous_quot_lift _ hf⟩
  intro a b r
  cases r with
  | glue x =>
    have h : halfTime 0 = 0 := by ext; norm_num [halfTime]
    exact Prod.ext (suspMk_eq_point (Or.inl h)) rfl
  | base t =>
    exact Prod.ext (suspMk_eq_point (Or.inr (Or.inr rfl))) (degMap q).point_eq

lemma cylinderPoint (q : ℕ) (t : I) (x : K)
    (h : suspMk K (halfTime t) x = (suspension K).point) :
    track q t x = tip q (degMap q x) := by
  rcases (suspMk_eq_point_iff _ _ _).mp h with ht|ht|hx
  · have hz : halfTime 0 = 0 := by ext; norm_num [halfTime]
    have : t = 0 := halfInj (ht.trans hz.symm)
    subst t
    exact Quot.sound (Rel.glue x)
  · have e : t.val / 2 = 1 := congrArg Subtype.val ht
    linarith [t.property.2]
  · subst x
    change track q t K.point = tip q ((degMap q).hom K.point)
    rw [(degMap q).point_eq]
    exact Quot.sound (Rel.base t)

lemma coordinates_injective (q : ℕ) : Function.Injective (coordinates q) := by
  rintro ⟨⟨⟨t,x⟩⟩|⟨x⟩⟩ ⟨⟨⟨u,y⟩⟩|⟨y⟩⟩ h
  · have e : suspMk K (halfTime t) x = suspMk K (halfTime u) y := congrArg Prod.fst h
    have d : degMap q x = degMap q y := congrArg Prod.snd h
    rcases (suspMk_eq_iff _ _ _ _ _).mp e with a|⟨a,b⟩
    · obtain rfl := halfInj (congrArg Prod.fst a)
      obtain rfl : x = y := congrArg Prod.snd a
      rfl
    · exact (cylinderPoint q t x (suspMk_eq_point a)).trans
        ((congrArg (fun z => tip q z) d).trans (cylinderPoint q u y (suspMk_eq_point b)).symm)
  · exact (cylinderPoint q t x (congrArg Prod.fst h)).trans
      (congrArg (fun z => tip q z) (congrArg Prod.snd h))
  · exact ((cylinderPoint q u y (congrArg Prod.fst h.symm)).trans
      (congrArg (fun z => tip q z) (congrArg Prod.snd h.symm))).symm
  · exact congrArg (fun z => tip q z) (congrArg Prod.snd h)

theorem cylinderTopology (q : ℕ) : CompactSpace (Y q) ∧ T2Space (Y q) ∧ IsCGWH (Y q) := by
  let B := based (ULift.{0} Bool) (ULift.up false)
  let : T2Space B := inferInstanceAs (T2Space (ULift.{0} Bool))
  let : CompactSpace B := inferInstanceAs (CompactSpace (ULift.{0} Bool))
  let : T2Space K := suspension_t2 B
  let : CompactSpace K := by
    change CompactSpace (suspension B)
    exact isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
  let : T2Space (suspension K) := suspension_t2 K
  let : T2Space (Y q) := T2Space.of_injective_continuous (coordinates_injective q)
    (coordinates q).continuous
  let : CompactSpace (Y q) :=
    isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
  exact ⟨inferInstance,inferInstance,inferInstance,weakHausdorff_of_t2⟩

end

omit [SymmetricCategory Sp.{0}] in
theorem rootOfExtension {A : Sp.{0}} [MonObj A] (k : A ⟶ R) [IsMonHom k]
    (q : ℕ) (f : BasedMap (Y q) (R.val.level 1))
    (hf : f.comp (track q 1) = ((show Map A R from k).level 1).comp
      (fromLoop (circleLoop (generator s A)))) :
    ∃ b : Lp R, GenLoop.Homotopic (copies b q) (circleLoop (generator s R)) := by
  have e : (show Map A R from k).level 0 (generator s A) = generator s R := by
    exact congrArg (fun g : 𝟙_ Sp.{0} ⟶ R =>
      (show Map _ _ from g).level 0 (s 0 ⟨unit 0⟩)) (IsMonHom.one_hom k)
  have eq : mapLoop f (mapLoop (track q 1) idLoop) = circleLoop (generator s R) := by
    change mapLoop (f.comp (track q 1)) idLoop = _
    rw [hf]
    change mapLoop ((show Map A R from k).level 1)
      (mapLoop (fromLoop (circleLoop (generator s A))) idLoop) = _
    rw [fromLoop_id]
    apply GenLoop.ext
    intro w
    exact ((show Map A R from k).natural (circle 0 (w 0)) (generator s A)).trans
      (congrArg (R.val.act (circle 0 (w 0))) e)
  have he := mapLoop_homotopic f (root q)
  rw [map_copies,eq] at he
  exact ⟨_,he⟩

theorem localizationOfExtension (h : Coherent d s) {p : ℕ} {hp : p.Prime}
    {A : Sp.{0}} [MonObj A] (k : A ⟶ R) [IsMonHom k]
    (lift : ∀ q : ℕ, (q : ℤ) ∈ LocalizationSpec.away p hp →
      ∃ f : BasedMap (Y q) (R.val.level 1),
        f.comp (track q 1) = ((show Map A R from k).level 1).comp
          (fromLoop (circleLoop (generator s A))))
    (filtration : ∀ (j : ℤ) (m : ℕ), ∃ (Z : StructuredBordismSpec.Seq)
      (f : restrict A ⟶ Z) (g : Z ⟶ restrict R), f ≫ g = restriction.map k ∧
      AwayEquiv (LocalizationSpec.away p hp) ((stableGroupFunctor j).map f) ∧
      Function.Bijective ((stablePiNatTrans g.hom j).app m)) :
    ∀ j : ℤ, IsLocalizedModule (LocalizationSpec.away p hp)
      (((stableGroupFunctor j).map (restriction.map k)).hom.toIntLinearMap) := by
  apply localizationOfRoots h k
  · intro q hq
    obtain ⟨f,hf⟩ := lift q hq
    exact rootOfExtension k q f hf
  · exact fun j => finiteStages _ j (filtration j)

end Attachment

namespace Extension
open Topology
open Attachment
open private compactlyGenerated_kification continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

section
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]

/-- A small set of expressions can be evaluated in a large family of spaces.
Use the quotient by equality of evaluations and the compactly generated
topology induced by all evaluations. -/
structure Tests where
  W : Type
  base : W
  Idx : Type 1
  X : Idx → BasedSpace.{0}
  good : ∀ i, IsCGWH (X i)
  eval : ∀ i, W → X i

namespace Tests
variable (T : Tests)

def rel : Setoid T.W where
  r a b := ∀ i, T.eval i a = T.eval i b
  iseqv := ⟨fun _ _ => rfl,fun h i => (h i).symm,fun h k i => (h i).trans (k i)⟩

def read (i : T.Idx) : Quotient T.rel → T.X i :=
  Quotient.lift (T.eval i) (fun _ _ h => h i)

abbrev initial : TopologicalSpace (Quotient T.rel) :=
  ⨅ i, TopologicalSpace.induced (T.read i) inferInstance

def space : BasedSpace.{0} :=
  letI := @TopologicalSpace.compactlyGenerated.{0} _ T.initial
  based (Quotient T.rel) ⟦T.base⟧

def check (i : T.Idx) : T.space → T.X i := T.read i

lemma ext {x y : T.space} (e : ∀ i, T.check i x = T.check i y) : x = y := by
  obtain ⟨a⟩ := x
  obtain ⟨b⟩ := y
  exact Quotient.sound e

lemma continuous_check (i : T.Idx) : Continuous (T.check i) := by
  have h : Continuous[T.initial,inferInstance] (T.read i) :=
    continuous_iInf_dom (i := i) continuous_induced_dom
  exact @Continuous.comp T.space (Quotient T.rel) (T.X i) _ T.initial _ id (T.read i) h (@continuous_from_kification_id.{0} _ T.initial)

lemma into {B : Type} [TopologicalSpace B] [UCompactlyGeneratedSpace.{0} B]
    {f : B → T.space} (h : ∀ i, Continuous (fun b => T.check i (f b))) : Continuous f :=
  @intoK.{0} B (Quotient T.rel) _ T.initial _ f
    (continuous_iInf_rng.mpr fun i => continuous_induced_rng.mpr (h i))

lemma convenient : IsCGWH T.space := by
  refine ⟨@compactlyGenerated_kification.{0} _ T.initial,?_⟩
  intro K a b
  have e : {x | a x = b x} = ⋂ i, {x | T.check i (a x) = T.check i (b x)} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun h i => congrArg (T.check i) h, T.ext⟩
  rw [e]
  exact isClosed_iInter fun i => (T.good i).2 K
    ⟨_,(T.continuous_check i).comp a.continuous⟩ ⟨_,(T.continuous_check i).comp b.continuous⟩

end Tests
end

variable (d s) (A : Sp.{0}) [MonObj A] (S : Submonoid ℤ)

variable {s A S} (M : Model s A S)

def products : Pairing M.X M.X M.X :=
  postPair (pairing (d M.X M.X)) (show Map _ _ from MonObj.mul (X := M.X))

variable (s A S)
def tests (n : ℕ) : Tests where
  W := Word A S n
  base := .old (A.val.level n).point
  Idx := Model s A S
  X M := M.X.val.level n
  good M := M.X.property.convenient n
  eval M := interpret d M

abbrev level (n : ℕ) := (tests d s A S n).space
variable {s A S} {a b n : ℕ}

def ev (n : ℕ) : level d s A S n → M.X.val.level n := (tests d s A S n).check M

lemma ev_point (n : ℕ) : ev d M n (level d s A S n).point = (M.X.val.level n).point :=
  ((show Map _ _ from M.k).level n).point_eq

lemma ev_cont (n : ℕ) : Continuous (ev d M n) := (tests d s A S n).continuous_check M

variable {d}
lemma separate {x y : level d s A S n} (e : ∀ M : Model s A S, ev d M n x = ev d M n y) :
    x = y := (tests d s A S n).ext e

def move (i : J a b) : level d s A S a → level d s A S b :=
  Quotient.map (Word.move i) (fun _ _ h M => congrArg (M.X.val.act i) (h M))

lemma ev_move (i : J a b) (x : level d s A S a) :
    ev d M b (move i x) = M.X.val.act i (ev d M a x) := by
  obtain ⟨x⟩ := x
  rfl

def mult (x : level d s A S a) (y : level d s A S b) : level d s A S (a+b) :=
  Quotient.map₂ (sa := (tests d s A S a).rel) (sb := (tests d s A S b).rel) (sc := (tests d s A S (a+b)).rel) (fun u v => Word.mul u v) (fun _ _ h _ _ k M =>
    congrArg₂ ((products d M).pair a b) (h M) (k M)) x y

lemma ev_mult (x : level d s A S a) (y : level d s A S b) :
    ev d M _ (mult x y) = (products d M).pair a b (ev d M a x) (ev d M b y) := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  rfl


variable (d s A S)
def diagram : Diagram.{0} where
  level := level d s A S
  act := move

lemma valid : IsSpectrum (diagram d s A S) where
  convenient := fun n => (tests d s A S n).convenient
  continuous a b := by
    let : UCompactlyGeneratedSpace.{0} (level d s A S a) := (tests d s A S a).convenient.1
    let : UCompactlyGeneratedSpace.{0} (J a b × level d s A S a) := Convolution.prodCG _
    change Continuous (fun p : J a b × level d s A S a => move p.1 p.2)
    apply (tests d s A S b).into
    intro M
    change Model s A S at M
    change Continuous (fun p : J a b × level d s A S a => ev d M b (move p.1 p.2))
    simp only [ev_move]
    exact (M.X.property.continuous a b).comp (continuous_fst.prodMk
      ((ev_cont d M a).comp continuous_snd))
  infinity a b x := by
    apply separate
    intro M
    change ev d M b (move (∞ : J a b) x) = ev d M b (level d s A S b).point
    rw [ev_move,ev_point,M.X.property.infinity]
  based := by
    intro a b i
    apply separate
    intro M
    change ev d M b (move i (level d s A S a).point) = ev d M b (level d s A S b).point
    rw [ev_move,ev_point,ev_point,M.X.property.based]
  identity a x := by
    apply separate
    intro M
    change ev d M a (move (unit a) x) = ev d M a x
    rw [ev_move,M.X.property.identity]
  composition := by
    intro a b c j i x
    apply separate
    intro M
    change ev d M c (move (compose j i) x) = ev d M c (move j (move i x))
    rw [ev_move,ev_move,ev_move,M.X.property.composition]

def obj : Sp.{0} := ⟨diagram d s A S, valid d s A S⟩

def ofOld (n : ℕ) (x : A.val.level n) : level d s A S n :=
  Quotient.mk (tests d s A S n).rel (Word.old x)

def incl : Map A (obj d s A S) where
  level n := ⟨⟨ofOld d s A S n,by
    let : UCompactlyGeneratedSpace.{0} (A.val.level n) := (A.property.convenient n).1
    exact (tests d s A S n).into (fun M => ((show Map _ _ from M.k).level n).hom.continuous)⟩,rfl⟩
  natural := by
    intro a b i x
    apply separate
    intro M
    exact (show Map _ _ from M.k).natural i x

variable {s A S}
def projection : Map (obj d s A S) M.X where
  level n := ⟨⟨ev d M n,ev_cont d M n⟩,ev_point d M n⟩
  natural := fun i x => ev_move M i x


variable (s A S)
def multiplication : Pairing (obj d s A S) (obj d s A S) (obj d s A S) where
  pair _ _ x y := mult x y
  cont a b := by
    let X := level d s A S a
    let Z := level d s A S b
    let : UCompactlyGeneratedSpace.{0} (Spaces.product X Z) :=
      @compactlyGenerated_kification.{0} (X × Z) instTopologicalSpaceProd
    change Continuous (fun p : Spaces.product X Z => mult p.1 p.2)
    apply (tests d s A S (a+b)).into
    intro M
    change Model s A S at M
    change Continuous (fun p : Spaces.product X Z => ev d M _ (mult p.1 p.2))
    simp only [ev_mult]
    have h : @Continuous (Spaces.product X Z) (X × Z) _ instTopologicalSpaceProd id :=
      @continuous_from_kification_id.{0} (X × Z) instTopologicalSpaceProd
    exact ((products d M).cont a b).comp
      (@intoK.{0} (Spaces.product X Z) (M.X.val.level a × M.X.val.level b) _
        instTopologicalSpaceProd _ _ (((ev_cont d M a).comp h.fst).prodMk
          ((ev_cont d M b).comp h.snd)))
  left a b y := by
    apply separate
    intro M
    change ev d M _ (mult (level d s A S a).point y) = ev d M _ (level d s A S (a+b)).point
    rw [ev_mult,ev_point,ev_point,(products d M).left]
  right a b x := by
    apply separate
    intro M
    change ev d M _ (mult x (level d s A S b).point) = ev d M _ (level d s A S (a+b)).point
    rw [ev_mult,ev_point,ev_point,(products d M).right]
  nat := by
    intro a b c e i j x y
    apply separate
    intro M
    change ev d M _ (mult (move i x) (move j y)) =
      ev d M _ (move (directSum i j) (mult x y))
    rw [ev_mult,ev_move,ev_move,ev_move,ev_mult,(products d M).nat]

abbrev inclusionMap : A ⟶ obj d s A S := incl d s A S
abbrev mu : obj d s A S ⊗ obj d s A S ⟶ obj d s A S :=
  Convolution.liftPair (d _ _) (multiplication d s A S)

variable {s A S}
abbrev pr : obj d s A S ⟶ M.X := projection d M

lemma incl_pr : inclusionMap d s A S ≫ pr d M = M.k := by
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro x
  rfl

variable {d}
lemma joint {Z : Sp.{0}} {f g : Z ⟶ obj d s A S}
    (h : ∀ M : Model s A S, f ≫ pr d M = g ≫ pr d M) : f = g := by
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro x
  apply separate
  intro M
  exact congrArg (fun u : Z ⟶ M.X => (show Map _ _ from u).level n x) (h M)

lemma mu_pr (h : Coherent d s) :
    mu d s A S ≫ pr d M = (pr d M ⊗ₘ pr d M) ≫ MonObj.mul := by
  apply Convolution.extP (d _ _)
  intro a b x y
  change ev d M _
    ((Convolution.liftPair (d _ _) (multiplication d s A S)).level _ ((d _ _).p a b x y)) =
    (show Map _ _ from MonObj.mul (X := M.X)).level _
      ((show Map _ _ from (pr d M ⊗ₘ pr d M)).level _ ((d _ _).p a b x y))
  rw [Convolution.liftP,h.2.2.1 _ _ _ _ (projection d M) (projection d M)]
  exact ev_mult M x y


section
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
open scoped MonObj
variable {D : Type*} [Category D] [MonoidalCategory D]
    {X Z : D} [MonObj Z] (u : 𝟙_ D ⟶ X) (m : X ⊗ X ⟶ X)
    (f : X ⟶ Z) (hu : u ≫ f = η) (hm : m ≫ f = (f ⊗ₘ f) ≫ μ)

include hu hm in
private lemma leftLaw : (u ▷ X ≫ m) ≫ f = (λ_ X).hom ≫ f := by
  rw [← tensorHom_id,Category.assoc,hm,tensorHom_comp_tensorHom_assoc,hu,Category.id_comp,
    ← leftUnitor_naturality f,← MonObj.one_mul Z,← id_tensorHom,← tensorHom_id,
    tensorHom_comp_tensorHom_assoc,Category.id_comp,Category.comp_id]

include hu hm in
private lemma rightLaw : (X ◁ u ≫ m) ≫ f = (ρ_ X).hom ≫ f := by
  rw [← id_tensorHom,Category.assoc,hm,tensorHom_comp_tensorHom_assoc,hu,Category.id_comp,
    ← rightUnitor_naturality f,← MonObj.mul_one Z,← tensorHom_id,← id_tensorHom,
    tensorHom_comp_tensorHom_assoc,Category.id_comp,Category.comp_id]

include hm in
private lemma assocLaw :
    (m ▷ X ≫ m) ≫ f = ((α_ X X X).hom ≫ X ◁ m ≫ m) ≫ f := by
  have e := congrArg (fun z => ((f ⊗ₘ f) ⊗ₘ f) ≫ z) (MonObj.mul_assoc Z)
  rw [← tensorHom_id,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
    Category.comp_id,associator_naturality_assoc,tensorHom_comp_tensorHom_assoc,
    Category.comp_id] at e
  simp only [← tensorHom_id,← id_tensorHom,Category.assoc,hm,tensorHom_comp_tensorHom_assoc,
    Category.id_comp]
  exact e

include hm in
private lemma commLaw [SymmetricCategory D] [IsCommMonObj Z] :
    ((β_ X X).hom ≫ m) ≫ f = m ≫ f := by
  rw [Category.assoc,hm,← BraidedCategory.braiding_naturality_assoc,
    IsCommMonObj.mul_comm]
end

open scoped MonObj
variable (d)
lemma eta_pr : (η[A] ≫ inclusionMap d s A S) ≫ pr d M = η[M.X] := by
  rw [Category.assoc,incl_pr,IsMonHom.one_hom]

variable {d} (h : Coherent d s)
@[instance_reducible] def ring (A : Sp.{0}) [MonObj A] (S : Submonoid ℤ) (h : Coherent d s) :
    MonObj (obj d s A S) where
  one := η[A] ≫ inclusionMap d s A S
  mul := mu d s A S
  one_mul := joint fun M => leftLaw _ _ _ (eta_pr d M) (mu_pr M h)
  mul_one := joint fun M => rightLaw _ _ _ (eta_pr d M) (mu_pr M h)
  mul_assoc := joint fun M => assocLaw _ _ (mu_pr M h)

theorem comm (A : Sp.{0}) [MonObj A] (S : Submonoid ℤ) (h : Coherent d s) :
    letI := ring A S h
    IsCommMonObj (obj d s A S) := by
  letI := ring A S h
  exact ⟨joint fun M => commLaw (mu d s A S) _ (mu_pr M h)⟩

theorem strict (A : Sp.{0}) [MonObj A] (S : Submonoid ℤ) (h : Coherent d s) :
    letI := ring A S h
    IsMonHom (inclusionMap d s A S) := by
  letI := ring A S h
  refine ⟨rfl,?_⟩
  change MonObj.mul ≫ inclusionMap d s A S = (inclusionMap d s A S ⊗ₘ inclusionMap d s A S) ≫ mu d s A S
  apply joint
  intro M
  rw [Category.assoc,incl_pr,IsMonHom.mul_hom,Category.assoc,mu_pr M h,
    tensorHom_comp_tensorHom_assoc,incl_pr]


variable (d s A S)
def letter (q : ℕ) (hq : (q : ℤ) ∈ S) (y : Y q) : level d s A S 1 :=
  Quotient.mk (tests d s A S 1).rel (Word.letter q hq y)

def attach (q : ℕ) (hq : (q : ℤ) ∈ S) :
    BasedMap (Y q) ((obj d s A S).val.level 1) where
  hom := ⟨letter d s A S q hq, by
    let : UCompactlyGeneratedSpace.{0} (Y q) := (cylinderTopology q).2.2.1
    apply (tests d s A S 1).into
    intro M
    change Model s A S at M
    exact (M.attach q hq).hom.continuous⟩
  point_eq := by
    apply separate
    intro M
    exact (M.attach q hq).point_eq.trans (ev_point d M 1).symm

theorem edge (q : ℕ) (hq : (q : ℤ) ∈ S) :
    (attach d s A S q hq).comp (track q 1) =
      ((incl d s A S).level 1).comp (unitCircle s A) := by
  apply BasedMap.ext
  intro x
  apply separate
  intro M
  exact congrArg (fun f : BasedMap K (M.X.val.level 1) => f x) (M.edge q hq)

variable {d s}
def free (h : Coherent d s) : Model s A S where
  X := obj d s A S
  mon := ring A S h
  comm := comm A S h
  k := inclusionMap d s A S
  hom := strict A S h
  attach := attach d s A S
  edge := edge d s A S

variable {A S}

theorem projection_strict (h : Coherent d s) :
    letI := ring A S h
    IsMonHom (pr d M) := by
  letI := ring A S h
  exact ⟨eta_pr d M,mu_pr M h⟩

theorem projection_attach (q : ℕ) (hq : (q : ℤ) ∈ S) :
    ((projection d M).level 1).comp (attach d s A S q hq) = M.attach q hq := by
  apply BasedMap.ext
  intro y
  rfl


theorem preservePair (h : Coherent d s) {X Z : Sp.{0}} [MonObj X] [MonObj Z]
    (f : X ⟶ Z) [IsMonHom f] (a b : ℕ) (x : X.val.level a) (y : X.val.level b) :
    (show Map _ _ from f).level _
      ((show Map _ _ from MonObj.mul (X := X)).level _ ((d X X).p a b x y)) =
      (show Map _ _ from MonObj.mul (X := Z)).level _ ((d Z Z).p a b
        ((show Map _ _ from f).level _ x) ((show Map _ _ from f).level _ y)) := by
  change (show Map _ _ from MonObj.mul ≫ f).level _ ((d X X).p a b x y) = _
  rw [IsMonHom.mul_hom]
  exact congrArg ((show Map _ _ from MonObj.mul (X := Z)).level _)
    (h.2.2.1 X X Z Z f f a b x y)

def wordClass (w : Word A S n) : level d s A S n :=
  Quotient.mk (tests d s A S n).rel w

/-- The distinguished maps to the test models are the only algebra maps
with their prescribed values on the original ring and the new letters. -/
theorem unique (h : Coherent d s) :
    letI := ring A S h
    ∀ (f : obj d s A S ⟶ M.X) [IsMonHom f],
      inclusionMap d s A S ≫ f = M.k →
      (∀ q hq, ((show Map _ _ from f).level 1).comp (attach d s A S q hq) = M.attach q hq) →
      f = pr d M := by
  letI := ring A S h
  intro f hf old fresh
  let g : Map _ _ := f
  have e {n} (w : Word A S n) :
      g.level n (wordClass (s := s) (d := d) w) = interpret d M w := by
    induction w with
    | old x =>
      exact congrArg (fun j : A ⟶ M.X => (show Map _ _ from j).level _ x) old
    | letter q hq y =>
      exact congrArg (fun j : BasedMap (Y q) (M.X.val.level 1) => j y) (fresh q hq)
    | move i x ih =>
      exact (g.natural i (wordClass (s := s) (d := d) x)).trans
        (congrArg (M.X.val.act i) ih)
    | @mul a b x y hx hy =>
      let u := wordClass (s := s) (d := d) x
      let v := wordClass (s := s) (d := d) y
      have t := preservePair h f a b u v
      change g.level _ ((Convolution.liftPair (d _ _) (multiplication d s A S)).level _
        ((d _ _).p a b u v)) = (products d M).pair a b (g.level a u) (g.level b v) at t
      rw [Convolution.liftP] at t
      exact t.trans (congrArg₂ ((products d M).pair a b) hx hy)
  apply Map.ext
  funext n
  apply BasedMap.ext
  rintro ⟨w⟩
  exact e w

section
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]

lemma dim {a b : ℕ} (p : Total a b) : a ≤ b := by
  have e := LinearMap.finrank_le_finrank_of_injective (f := p.emb.toLinearMap) p.emb.injective
  simpa [V] using e
end

lemma weight_bound (w : Word A S n) :
    weight w ≤ n ∨ wordClass (d := d) (s := s) w = (level d s A S n).point := by
  induction w with
  | old x => exact .inl (Nat.zero_le _)
  | letter q hq y => exact .inl le_rfl
  | @move a b i w ih =>
    rcases ih with e|e
    · cases i with
      | some p => exact .inl (le_trans e (dim p))
      | none => exact .inr ((obj d s A S).property.infinity a b
          (wordClass (s := s) (d := d) w))
    · right
      change (obj d s A S).val.act i (wordClass (s := s) (d := d) w) = _
      rw [e]
      exact (obj d s A S).property.based i
  | @mul a b u v hu hv =>
    change weight u + weight v ≤ a+b ∨
      (multiplication d s A S).pair a b (wordClass (d := d) (s := s) u)
        (wordClass (d := d) (s := s) v) = _
    rcases hu with e|e
    · rcases hv with f|f
      · exact .inl (Nat.add_le_add e f)
      · rw [f]
        exact .inr ((multiplication d s A S).right _ _ _)
    · rw [e]
      exact .inr ((multiplication d s A S).left _ _ _)

variable (d s A S) (r : ℕ)

def bounded (n : ℕ) (x : level d s A S n) : Prop :=
  ∃ w : Word A S n, weight w ≤ r ∧ wordClass (d := d) (s := s) w = x

lemma point_bounded (n : ℕ) : bounded d s A S r n (level d s A S n).point :=
  ⟨.old (A.val.level n).point,Nat.zero_le _,rfl⟩

lemma all_bounded (n : ℕ) (h : n ≤ r) (x : level d s A S n) : bounded d s A S r n x := by
  obtain ⟨w⟩ := x
  rcases weight_bound (s := s) (d := d) w with e|e
  · exact ⟨w,le_trans e h,rfl⟩
  · change bounded d s A S r n (wordClass w)
    rw [e]
    exact point_bounded _ _ _ _ _ _

abbrev Part (n : ℕ) := {x : level d s A S n // bounded d s A S r n x}

def part (n : ℕ) : BasedSpace.{0} :=
  letI := TopologicalSpace.compactlyGenerated.{0} (Part d s A S r n)
  based (Part d s A S r n) ⟨_,point_bounded d s A S r n⟩

variable {d s A S r}
def forgetPoint (x : part d s A S r n) : level d s A S n :=
  (show Part d s A S r n from x).val

lemma forget_inj :
    Function.Injective (forgetPoint (d := d) (s := s) (A := A) (S := S) (r := r) (n := n)) :=
  fun _ _ e => Subtype.ext e

lemma forget_cont :
    Continuous (forgetPoint (d := d) (s := s) (A := A) (S := S) (r := r) (n := n)) :=
  @Continuous.comp (part d s A S r n) (Part d s A S r n) (level d s A S n)
    _ _ _ id Subtype.val continuous_subtype_val
    (@continuous_from_kification_id.{0} (Part d s A S r n) _)

lemma part_cont {B : Type} [TopologicalSpace B] [UCompactlyGeneratedSpace.{0} B]
    {f : B → part d s A S r n} (e : Continuous (fun x => forgetPoint (f x))) : Continuous f :=
  @intoK.{0} B (Part d s A S r n) _ _ _ f (continuous_induced_rng.mpr e)

variable (d s A S r)
lemma part_good (n : ℕ) : IsCGWH (part d s A S r n) := by
  refine ⟨@compactlyGenerated_kification.{0} (Part d s A S r n) _,?_⟩
  intro K a b
  have e : {x | a x = b x} = {x | forgetPoint (a x) = forgetPoint (b x)} := by
    ext x
    exact forget_inj.eq_iff.symm
  rw [e]
  exact (tests d s A S n).convenient.2 K
    ⟨_,forget_cont.comp a.continuous⟩ ⟨_,forget_cont.comp b.continuous⟩

def subdiagram : Diagram.{0} where
  level := part d s A S r
  act {a b} i x := (show Part d s A S r b from
    ⟨move i (forgetPoint x),by
      obtain ⟨w,e,u⟩ := (show Part d s A S r a from x).property
      exact ⟨.move i w,e,congrArg (move i) u⟩⟩)

lemma subvalid : IsSpectrum (subdiagram d s A S r) where
  convenient := part_good d s A S r
  continuous a b := by
    let : UCompactlyGeneratedSpace.{0} (part d s A S r a) := (part_good d s A S r a).1
    let : UCompactlyGeneratedSpace.{0} (J a b × part d s A S r a) := Convolution.prodCG _
    change Continuous (fun p : J a b × part d s A S r a =>
      (subdiagram d s A S r).act p.1 p.2)
    apply part_cont
    exact ((obj d s A S).property.continuous a b).comp
      (continuous_fst.prodMk (forget_cont.comp continuous_snd))
  infinity a b x := forget_inj ((obj d s A S).property.infinity a b (forgetPoint x))
  based i := forget_inj ((obj d s A S).property.based i)
  identity a x := forget_inj ((obj d s A S).property.identity a (forgetPoint x))
  composition j i x := forget_inj ((obj d s A S).property.composition j i (forgetPoint x))

def stage : Sp.{0} := ⟨subdiagram d s A S r, subvalid d s A S r⟩

def intoStage : Map A (stage d s A S r) where
  level n := ⟨⟨fun x => (show Part d s A S r n from
    ⟨ofOld d s A S n x,.old x,Nat.zero_le _,rfl⟩),by
      let : UCompactlyGeneratedSpace.{0} (A.val.level n) := (A.property.convenient n).1
      apply part_cont
      exact ((incl d s A S).level n).hom.continuous⟩,rfl⟩
  natural := by
    intro a b i x
    apply forget_inj
    exact (incl d s A S).natural i x

def toRing : Map (stage d s A S r) (obj d s A S) where
  level n := ⟨⟨forgetPoint,forget_cont⟩,rfl⟩
  natural _ _ := rfl

def raiseBound (x : part d s A S r n) : part d s A S (r+1) n :=
  (show Part d s A S (r+1) n from ⟨forgetPoint x, by
    obtain ⟨w,e,u⟩ := (show Part d s A S r n from x).property
    exact ⟨w,Nat.le_succ_of_le e,u⟩⟩)

def step : Map (stage d s A S r) (stage d s A S (r+1)) where
  level n := ⟨⟨raiseBound d s A S r,by
    let : UCompactlyGeneratedSpace.{0} (part d s A S r n) := (part_good d s A S r n).1
    change Continuous (raiseBound (n := n) d s A S r)
    apply part_cont
    exact forget_cont (d := d) (s := s) (A := A) (S := S) (r := r) (n := n)⟩,rfl⟩
  natural _ _ := rfl

def atBound (n : ℕ) (h : n ≤ r) : BasedMap (level d s A S n) (part d s A S r n) :=
  ⟨⟨fun x => (show Part d s A S r n from ⟨x,all_bounded d s A S r n h x⟩),by
    let : UCompactlyGeneratedSpace.{0} (level d s A S n) := (tests d s A S n).convenient.1
    apply part_cont
    exact continuous_id⟩,rfl⟩

lemma stage_bijective (j : ℤ) (m : ℕ) (h : tailStart j + m ≤ r) :
    Function.Bijective ((stablePiNatTrans
      (restriction.map (toRing d s A S r)).hom j).app m) := by
  let l := atBound d s A S r _ h
  let f := (toRing d s A S r).level (tailStart j + m)
  let u := piMap l (excessDegree j + m)
  let v := piMap f (excessDegree j + m)
  have left : Function.LeftInverse u v := by
    rintro ⟨a⟩
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun _ => rfl
  have right : Function.RightInverse u v := by
    rintro ⟨a⟩
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun _ => rfl
  exact (show Function.Bijective v from ⟨left.injective,right.surjective⟩)

variable {d s A S}

/-- Enough to check the initial stage and each single attachment. -/
lemma finiteEquiv (j : ℤ)
    (zero : AwayEquiv S ((stableGroupFunctor j).map (restriction.map (intoStage d s A S 0))))
    (succ : ∀ i, AwayEquiv S ((stableGroupFunctor j).map (restriction.map (step d s A S i)))) :
    AwayEquiv S ((stableGroupFunctor j).map (restriction.map (intoStage d s A S r))) := by
  induction r with
  | zero => exact zero
  | succ r ih =>
    have e : restriction.map (intoStage d s A S (r+1)) =
        restriction.map (intoStage d s A S r) ≫ restriction.map (step d s A S r) := by
      rfl
    rw [e,Functor.map_comp]
    exact ih.comp (succ r)

theorem localized (h : Coherent d s) (A : Sp.{0}) [MonObj A] (p : ℕ) (hp : p.Prime)
    (zero : ∀ j, AwayEquiv (LocalizationSpec.away p hp)
      ((stableGroupFunctor j).map (restriction.map (intoStage d s A (LocalizationSpec.away p hp) 0))))
    (succ : ∀ j i, AwayEquiv (LocalizationSpec.away p hp)
      ((stableGroupFunctor j).map (restriction.map (step d s A (LocalizationSpec.away p hp) i)))) :
    ∀ j : ℤ, IsLocalizedModule (LocalizationSpec.away p hp)
      (((stableGroupFunctor j).map (restriction.map
        (inclusionMap d s A (LocalizationSpec.away p hp)))).hom.toIntLinearMap) := by
  let T := LocalizationSpec.away p hp
  letI := ring A T h
  letI := strict A T h
  apply localizationOfExtension h (inclusionMap d s A T)
  · exact fun q hq => ⟨attach d s A T q hq,edge d s A T q hq⟩
  intro j m
  let r := tailStart j + m
  exact ⟨restrict (stage d s A T r),restriction.map (intoStage d s A T r),
    restriction.map (toRing d s A T r),rfl,finiteEquiv r j (zero j) (succ j),
    stage_bijective d s A T r j m le_rfl⟩

section
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]

lemma torsionIso {X Y : AddCommGrpCat.{0}} (e : X ≅ Y)
    (h : ∀ x : X, ∃ z : S, z.val • x = 0) (y : Y) : ∃ z : S, z.val • y = 0 := by
  obtain ⟨z,hz⟩ := h (e.inv y)
  refine ⟨z,?_⟩
  apply (ConcreteCategory.isIso_iff_bijective e.inv).mp (by infer_instance) |>.1
  rw [map_zsmul,map_zero,hz]

open StableCones StableConesSpec

lemma ofTorsionCone {X Y : StructuredBordismSpec.Seq} (f : X ⟶ Y)
    (e : Torsion S (convenientMappingCofiber f).obj) (j : ℤ) :
    AwayEquiv S ((stableGroupFunctor j).map f) := by
  obtain ⟨hs,seq,_⟩ := StableCones.exactness.{0}
  have ex := (seq f).2
  let δ := stablePiMap (JointGeometry.StableExact.Specs.convenientBoundary f).hom (j+1) ≫ (hs.choose X.obj j).inv
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := ((ex j).2.2 x).mp hx
    obtain ⟨z,hz⟩ := e (j+1) y
    change δ y = x at hy
    refine ⟨z,?_⟩
    rw [← hy]
    exact (map_zsmul δ.hom z.val y).symm.trans
      ((congrArg δ.hom hz).trans (map_zero δ.hom))
  · intro y
    let i := stablePiMap (convenientCofiberInclusion f).hom j
    obtain ⟨z,hz⟩ := e j (i y)
    have he := (ex (j-1)).1
    rw [sub_add_cancel] at he
    refine ⟨z,(he (z.val • y)).mp ?_⟩
    change i (z.val • y) = 0
    rw [map_zsmul,hz]

lemma ofTorsionQuotient {X Y : StructuredBordismSpec.Seq} (f : X ⟶ Y)
    (e : ∀ n, hep (f.hom.level n)) (t : Torsion S (strictCofiber f.hom)) (j : ℤ) :
    AwayEquiv S ((stableGroupFunctor j).map f) := by
  apply ofTorsionCone
  intro i
  haveI := reflectionIso f
  haveI := coneToStrict_equivalence f e i
  let a := (asIso (stablePiMap (coneToStrict f.hom) i)).symm
  let b := (stablePiFunctor i).mapIso (asIso (reflection f))
  exact torsionIso (a ≪≫ b) (t i)

end

theorem stageZero_surj (h : Coherent d s) (n : ℕ) : Function.Surjective ((intoStage d s A S 0).level n) := by
  suffices aux : ∀ {m} (w : Word A S m), weight w = 0 →
      ∃ x, (incl d s A S).level m x = wordClass (d := d) (s := s) w by
    intro y
    obtain ⟨w,e,u⟩ := (show Part d s A S 0 n from y).property
    obtain ⟨x,hx⟩ := aux w (Nat.eq_zero_of_le_zero e)
    exact ⟨x,forget_inj (hx.trans u)⟩
  intro m w
  induction w with
  | old x => exact fun _ => ⟨x,rfl⟩
  | letter => intro e; cases e
  | move i x ih =>
    intro e
    obtain ⟨a,ha⟩ := ih e
    exact ⟨_,((incl d s A S).natural i a).trans
      (congrArg ((obj d s A S).val.act i) ha)⟩
  | @mul a b x y hx hy =>
    intro e
    change weight x + weight y = 0 at e
    obtain ⟨u,hu⟩ := hx (by omega)
    obtain ⟨v,hv⟩ := hy (by omega)
    refine ⟨(show Map _ _ from MonObj.mul (X := A)).level _ ((d A A).p a b u v),?_⟩
    apply separate
    intro M
    have pu : (show Map A M.X from M.k).level a u = interpret d M x :=
      congrArg (ev d M a) hu
    have pv : (show Map A M.X from M.k).level b v = interpret d M y :=
      congrArg (ev d M b) hv
    exact (preservePair h M.k a b u v).trans (congrArg₂ ((products d M).pair a b) pu pv)

lemma stageZero_iso (h : Coherent d s)
    (emb : ∀ n, IsEmbedding ((incl d s A S).level n).hom) :
    IsIso (show A ⟶ stage d s A S 0 from intoStage d s A S 0) := by
  let f := intoStage d s A S 0
  let g := toRing d s A S 0
  have inj (n) : Function.Injective (f.level n) :=
    fun _ _ e => (emb n).injective (congrArg (g.level n) e)
  have sur (n) : Function.Surjective (f.level n) := stageZero_surj h n
  let u (n) : BasedMap ((stage d s A S 0).val.level n) (A.val.level n) :=
    ⟨⟨Function.surjInv (sur n), by
      apply (emb n).continuous_iff.mpr
      exact (g.level n).hom.continuous.congr fun y =>
        congrArg (g.level n) (Function.surjInv_eq (sur n) y).symm⟩,
      inj n ((Function.surjInv_eq (sur n) _).trans (f.level n).point_eq.symm)⟩
  have fg (n) (y) : f.level n (u n y) = y := Function.surjInv_eq (sur n) _
  let v : Map (stage d s A S 0) A :=
    ⟨u,by
      intro a b i y
      apply inj b
      rw [fg,f.natural,fg]⟩
  refine ⟨⟨v,?_,?_⟩⟩
  · apply Map.ext
    funext n
    apply BasedMap.ext
    intro x
    exact inj n (fg n (f.level n x))
  · apply Map.ext
    funext n
    apply BasedMap.ext
    exact fg n

section
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
lemma equivIso {U V : AddCommGrpCat.{0}} (f : U ⟶ V) [IsIso f] : AwayEquiv S f where
  kernel x hx := by
    have e := ((ConcreteCategory.isIso_iff_bijective f).mp inferInstance).1
      (hx.trans (map_zero f.hom).symm)
    exact ⟨1,by rw [e,smul_zero]⟩
  image y := by
    obtain ⟨x,hx⟩ := ((ConcreteCategory.isIso_iff_bijective f).mp inferInstance).2 y
    exact ⟨1,x,by simpa using hx⟩
end

/-- The remaining point-set requirements on the explicit length filtration. -/
structure Layers (d : ∀ X Z : Sp.{0}, Day X Z (X ⊗ Z))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (A : Sp.{0}) [MonObj A] (S : Submonoid ℤ) : Prop where
  base : ∀ n, IsEmbedding ((incl d s A S).level n).hom
  extension : ∀ r n, StableConesSpec.hep ((step d s A S r).level n)
  quotient : ∀ r, Torsion S (StableCones.strictCofiber (restriction.map (step d s A S r)).hom)

theorem ofLayers (h : Coherent d s) (A : Sp.{0}) [MonObj A] (p : ℕ) (hp : p.Prime)
    (layers : Layers d s A (LocalizationSpec.away p hp)) :
    ∃ (R : Sp.{0}) (_ : MonObj R) (_ : IsCommMonObj R) (k : A ⟶ R),
      IsMonHom k ∧ ∀ j : ℤ, IsLocalizedModule (LocalizationSpec.away p hp)
        (((stableGroupFunctor j).map (restriction.map k)).hom.toIntLinearMap) := by
  let T := LocalizationSpec.away p hp
  refine ⟨obj d s A T,ring A T h,comm A T h,inclusionMap d s A T,strict A T h,
    localized h A p hp ?_ ?_⟩
  · intro j
    letI := stageZero_iso h layers.base
    exact equivIso ((stableGroupFunctor j).map (restriction.map
      (show A ⟶ stage d s A T 0 from intoStage d s A T 0)))
  · intro j i
    exact ofTorsionQuotient (restriction.map (step d s A T i))
      (layers.extension i) (layers.quotient i) j
end Extension

namespace Attachment
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
open Topology

lemma track_closed (q : ℕ) : IsClosedEmbedding (track q 1).hom := by
  let B := based (ULift.{0} Bool) (ULift.up false)
  let : CompactSpace B := inferInstanceAs (CompactSpace (ULift.{0} Bool))
  let : CompactSpace K := by
    change CompactSpace (suspension B)
    exact isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
  let : T2Space (Y q) := (cylinderTopology q).2.1
  apply (track q 1).hom.continuous.isClosedEmbedding
  intro x y e
  have a : suspMk K (halfTime 1) x = suspMk K (halfTime 1) y :=
    congrArg Prod.fst (congrArg (coordinates q) e)
  rcases (JointGeometry.RelativeExcision.SuspensionPairs.suspMk_eq_iff _ _ _ _ _).mp a with h|⟨h,k⟩
  · exact congrArg Prod.snd h
  have z : halfTime 1 ≠ 0 := by
    intro h
    have e : (1:ℝ)/2 = 0 := congrArg Subtype.val h
    norm_num at e
  have o : halfTime 1 ≠ 1 := by
    intro h
    have e : (1:ℝ)/2 = 1 := congrArg Subtype.val h
    norm_num at e
  exact ((h.resolve_left z).resolve_left o).trans ((k.resolve_left z).resolve_left o).symm

/-- At time u, the outer strip of width u/2 is used for the prescribed
homotopy. The lower edge stays fixed so the formula respects gluing. -/
private def run (u t : I) : I :=
  Set.projIcc 0 1 zero_le_one (min (2*t.val) (t.val + u.val/2))

private def restTime (u t : I) : I :=
  Set.projIcc 0 1 zero_le_one (u.val + 2*t.val - 2)

private lemma run_zero (t : I) : run 0 t = t := by
  unfold run
  rw [show (0 : I).val = 0 by rfl,zero_div,add_zero,min_eq_right (by linarith [t.property.1]),
    Set.projIcc_val]

private lemma run_bottom (u : I) : run u 0 = 0 := by
  apply Set.projIcc_of_le_left
  exact min_le_of_left_le (by simp)

variable {Z : BasedSpace.{0}} {q : ℕ}

private def strip (g : BasedMap (Y q) Z) (h : C(I × K,Z)) (u t : I) (x : K) :=
  if u.val + 2*t.val ≤ 2 then g (track q (run u t) x) else h (restTime u t,x)

private lemma strip_cont (g : BasedMap (Y q) Z) (h : C(I × K,Z))
    (e : ∀ x, h (0,x) = g (track q 1 x)) :
    Continuous (fun p : I × I × K => strip g h p.1 p.2.1 p.2.2) := by
  have ht : Continuous (fun p : I × K => track q p.1 p.2) :=
    continuous_quot_mk.comp continuous_inl
  unfold strip
  refine Continuous.if_le (g.hom.continuous.comp (ht.comp
    (Continuous.prodMk ?_ continuous_snd.snd)))
    (h.continuous.comp (Continuous.prodMk ?_ continuous_snd.snd)) ?_ continuous_const ?_
  · fun_prop
  · try unfold restTime
    fun_prop
  · fun_prop
  · rintro ⟨u,t,x⟩ eq
    change u.val + 2*t.val = 2 at eq
    have a : run u t = 1 := Set.projIcc_of_right_le _
      (le_min (by linarith [u.property.2]) (by linarith))
    have b : restTime u t = 0 := Set.projIcc_of_le_left _ (by linarith)
    change g (track q (run u t) x) = h (restTime u t,x)
    rw [a,b,e]

theorem track_hep (q : ℕ) : StableConesSpec.hep (track q 1) := by
  intro Z _ g h e hb
  let F : C(I × Raw,Z) :=
    ⟨fun p => Sum.elim (fun z => strip g h p.1 z.1 z.2) (fun x => g (tip q x)) p.2,by
      have hh : Continuous (fun p : I × K => g (tip q p.2)) :=
        g.hom.continuous.comp ((tip q).hom.continuous.comp continuous_snd)
      exact ((continuous_sumElim.2 ⟨strip_cont g h e,hh⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨u,z|x⟩ <;> rfl)⟩
  have eq (u : I) (a b : Raw) (r : Rel q a b) : F (u,a) = F (u,b) := by
    cases r with
    | glue x =>
      change strip g h u 0 x = g (tip q (degMap q x))
      unfold strip
      rw [ite_eq_left (by simp; linarith [u.property.2]),run_bottom]
      exact congrArg (fun y => g y) (Quot.sound (Rel.glue x))
    | base t =>
      change strip g h u t K.point = g (tip q K.point)
      unfold strip
      split
      · rw [(track q _).point_eq,(tip q).point_eq]
      · rw [hb,(tip q).point_eq,g.point_eq]
  refine ⟨liftInterval (r := Rel q) F eq,?_,?_⟩
  · rintro ⟨⟨⟨t,x⟩⟩|⟨x⟩⟩
    · change strip g h 0 t x = g (track q t x)
      unfold strip
      rw [ite_eq_left (by simp; linarith [t.property.2]),run_zero]
    · rfl
  · intro u x
    change strip g h u 1 x = h (u,x)
    unfold strip
    split
    · next a =>
      have z : u = 0 := Subtype.ext (by simp at a; exact le_antisymm a u.property.1)
      rw [z,run_zero,e]
    · have hu : restTime u 1 = u := by
        unfold restTime
        rw [show (1 : I).val = 1 by rfl,show u.val + 2 * 1 - 2 = u.val by ring,Set.projIcc_val]
      rw [hu]

end Attachment

namespace Moore
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
open JointGeometry.StableModels.Specs (suspendedSpectrum suspendedSpectrum_structure_mk)
open JointGeometry.StableExcision JointGeometry.StableExcision.Specs

variable (X : BasedSpace.{0})
lemma scale_first {k : ℕ} (a : CubicalLoop k X) (q : ℕ) :
    mapLoop (scale X (q+1)) (suspendFirstLoop a) =
      GenLoop.transAt 0 (suspendFirstLoop a) (mapLoop (scale X q) (suspendFirstLoop a)) := by
  apply GenLoop.ext
  intro w
  change scale X (q+1) (suspMk X (w 0) (a (Fin.tail w))) = _
  rw [scale_succ]
  have upd (t : I) : Fin.tail (Function.update w 0 t) = Fin.tail w := by
    funext i
    exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
  simp only [GenLoop.transAt,GenLoop.coe_copy,GenLoop.mk_apply,mapLoop,
    ContinuousMap.comp_apply,ContinuousMap.coe_mk,suspendFirstLoop,Function.update_self,upd]
  split <;> rfl


open Attachment

def meridian (x : X) : CubicalLoop 1 (suspension X) :=
  ⟨⟨fun w => suspMk X (w 0) x,(continuous_suspMk X).comp (f := fun w : Fin 1 → I => (w 0,x))
    ((continuous_apply (0 : Fin 1)).prodMk (continuous_const (y := x)))⟩,by
      rintro w ⟨i,hi⟩
      have h : w 0 = 0 ∨ w 0 = 1 := Subsingleton.elim i 0 ▸ hi
      exact suspMk_eq_point (h.imp_right Or.inl)⟩

lemma scale_meridian (x : X) (q : ℕ) :
    mapLoop (scale X q) (meridian X x) = copies (meridian X x) q := by
  induction q with
  | zero =>
    apply GenLoop.ext
    intro w
    rfl
  | succ q ih =>
    rw [copies,← ih]
    apply GenLoop.ext
    intro w
    change scale X (q+1) (suspMk X (w 0) x) = _
    rw [scale_succ]
    simp only [GenLoop.transAt,GenLoop.coe_copy,GenLoop.mk_apply,mapLoop,meridian,
      ContinuousMap.comp_apply,ContinuousMap.coe_mk,Function.update_self]
    split <;> rfl

lemma scale_degree (x : X) (q : ℕ) :
    (scale X q).comp (fromLoop (meridian X x)) =
      (fromLoop (meridian X x)).comp (degMap q) := by
  let f := fromLoop (meridian X x)
  have e : mapLoop (scale X q) (mapLoop f idLoop) =
      mapLoop f (mapLoop (degMap q) idLoop) := by
    unfold f degMap
    rw [fromLoop_id,scale_meridian,fromLoop_id,map_copies,fromLoop_id]
  apply BasedMap.ext
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨t,⟨b⟩⟩
  cases b
  · have h : suspMk (based (ULift.{0} Bool) (ULift.up false)) t (ULift.up false) = K.point :=
      suspMk_eq_point (Or.inr (Or.inr rfl))
    let l := (scale X q).comp (fromLoop (meridian X x))
    let r := (fromLoop (meridian X x)).comp (degMap q)
    exact (congrArg l.hom h).trans (l.point_eq.trans (r.point_eq.symm.trans (congrArg r.hom h.symm)))
  · exact congrArg (fun a : CubicalLoop 1 (suspension X) => a (fun _ => t)) e

def loopClass (k : ℕ) (a : CubicalLoop (k+2) (suspension X)) :
    HomotopyGroup.Pi (k+2) (suspension X) (suspension X).point := Quotient.mk' a

lemma scale_class (k : ℕ) (a : CubicalLoop (k+1) X) (q : ℕ) :
    loopClass X k (mapLoop (scale X q) (suspendFirstLoop a)) =
      loopClass X k (suspendFirstLoop a) ^ q := by
  induction q with
  | zero =>
    rw [pow_zero,HomotopyGroup.one_def]
    rfl
  | succ q ih =>
    rw [scale_first,pow_succ,← ih]
    exact (HomotopyGroup.mul_spec (p := mapLoop (scale X q) (suspendFirstLoop a))
      (q := suspendFirstLoop a) (i := 0)).symm

lemma asFirst {k l : ℕ} {Y : BasedSpace.{0}} (e : X = Y) (hl : l = k+1)
    (a : CubicalLoop l X) (b : CubicalLoop (k+2) (suspension Y))
    (h : HEq b (suspendFirstLoop a)) :
    ∃ c : CubicalLoop (k+1) Y, b = suspendFirstLoop c := by
  subst Y l
  exact ⟨a,eq_of_heq h⟩

lemma scaled (E : Spectrum.{0}) (q : ℕ) (j : ℤ)
    (x : stablePi (suspendedSpectrum E) j) :
    stablePiMap (degreeMap E q) j x = q • x := by
  obtain ⟨j,rfl⟩ : ∃ i : ℤ, j = i+1 := ⟨j-1,by omega⟩
  obtain ⟨e,_,rep⟩ := stableSuspensionComparison.{0}
  obtain ⟨y,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (e E j).hom).mp inferInstance).2 x
  obtain ⟨n,z,rfl⟩ := Concrete.colimit_exists_rep (stablePiDiagram E j) y
  obtain ⟨a⟩ := z
  let m := tailStart j + n - tailStart (j+1)
  obtain ⟨b,he,hb⟩ := rep E j n a
  rw [ConcreteCategory.comp_apply] at hb
  have p : tailStart j + n = tailStart (j+1) + m := by unfold m tailStart; omega
  have u : excessDegree j + n + 2 = excessDegree (j+1) + m + 1 := by
    unfold m tailStart excessDegree
    omega
  obtain ⟨c,hc⟩ := asFirst _ (congrArg E.stage p) u a b he
  subst b
  let D := stablePiDiagram (suspendedSpectrum E) (j+1)
  let t := stablePiNatTrans (degreeMap E q) (j+1)
  erw [hb]
  change colimMap t (colimit.ι D m (Quotient.mk' (suspendFirstLoop c))) =
    q • colimit.ι D m (Quotient.mk' (suspendFirstLoop c))
  rw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply,← map_nsmul]
  apply congrArg (colimit.ι D m)
  exact scale_class _ (excessDegree (j+1)+m) c q

lemma suspended_scalar {E : Spectrum.{0}} {f : E ⟶ E} (q : ℕ)
    (h : ∀ (j : ℤ) (x : stablePi E j), stablePiMap f j x = q • x)
    (j : ℤ) (x : stablePi (suspendedSpectrum E) j) :
    stablePiMap (suspendedMap f) j x = q • x := by
  obtain ⟨j,rfl⟩ : ∃ i : ℤ, j = i+1 := ⟨j-1,by omega⟩
  obtain ⟨e,nat,_⟩ := stableSuspensionComparison.{0}
  obtain ⟨y,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (e E j).hom).mp inferInstance).2 x
  rw [← ConcreteCategory.comp_apply,← nat,ConcreteCategory.comp_apply,h,map_nsmul]

/-- The square of the degree kills the cofiber. This does not require
that multiplication by the degree already vanish on the cofiber. -/
theorem square_kills {E : Spectrum.{0}} {f : E ⟶ E} (q : ℕ)
    (h : ∀ (j : ℤ) (x : stablePi E j), stablePiMap f j x = q • x)
    (j : ℤ) (x : stablePi (mappingCofiber f) j) : (q*q) • x = 0 := by
  let i := stablePiMap (cofiberInclusion f) j
  let b := stablePiMap (cofiberBoundary f) j
  have annih : q • b x = 0 := by
    rw [← suspended_scalar q h]
    exact ((stableCofiber_exact_at_suspension f j) (b x)).mpr ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := ((stableCofiber_exact_at_cone f j) (q • x)).mp
    (by rw [map_nsmul]; exact annih)
  rw [mul_smul,← hy,← map_nsmul,← h]
  exact ((stableCofiber_exact_at_target f j) _).mpr ⟨y,rfl⟩

theorem torsion (E : Spectrum.{0}) {q : ℕ} (hq : (q : ℤ) ∈ S) :
    Extension.Torsion S (mappingCofiber (degreeMap E q)) := by
  intro j x
  refine ⟨⟨_,S.mul_mem hq hq⟩,?_⟩
  change ((q : ℤ) * q) • x = 0
  rw [← Nat.cast_mul,natCast_zsmul]
  exact square_kills q (scaled E q) j x
end Moore

namespace Cone
open LevelModel (intervalObj orthTensor orthTag prodCG mkPair rawPair)
open Spaces SpaceBridge Topology TopologicalSpace
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_kprod_lift_left continuous_kprod_lift_right from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open scoped MonObj
abbrev L := intervalObj.{0}.val
abbrev obj (A : Sp.{0}) := orthTensor intervalObj.{0} A
abbrev tag (A : Sp.{0}) (t : I) : A ⟶ obj A := orthTag intervalObj A ⟨t⟩

section
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
variable {A : Sp.{0}} (F : Pairing A A A) (a b : ℕ)

def raw (x : L × A.val.level a) (y : L × A.val.level b) :=
  smashPoint L (A.val.level (a+b)) ⟨min x.1.down y.1.down⟩ (F.pair a b x.2 y.2)

lemma rawL (x : L × A.val.level a) (y : L × A.val.level b)
    (hx : x.1 = L.point ∨ x.2 = (A.val.level a).point) :
    raw F a b x y = (smash L (A.val.level (a+b))).point := by
  apply smashBase
  rcases hx with e|e
  · left
    rw [e]
    exact congrArg ULift.up (min_eq_left (show (0 : I) ≤ y.1.down from bot_le))
  · right
    rw [e,F.left]

lemma rawR (x : L × A.val.level a) (y : L × A.val.level b)
    (hy : y.1 = L.point ∨ y.2 = (A.val.level b).point) :
    raw F a b x y = (smash L (A.val.level (a+b))).point := by
  apply smashBase
  rcases hy with e|e
  · left
    rw [e]
    exact congrArg ULift.up (min_eq_right (show (0 : I) ≤ x.1.down from bot_le))
  · right
    rw [e,F.right]

def pair : smash L (A.val.level a) → smash L (A.val.level b) → smash L (A.val.level (a+b)) :=
  Quot.lift (fun x => Quot.lift (raw F a b x) (fun y z h =>
    (rawR F a b x y h.1).trans (rawR F a b x z h.2).symm)) (by
      intro x y h
      funext z
      induction z using Quot.inductionOn with
      | h z => exact (rawL F a b x z h.1).trans (rawL F a b y z h.2).symm)

def pairs : Pairing (obj A) (obj A) (obj A) where
  pair := pair F
  cont a b := by
    let X := A.val.level a
    let Y := A.val.level b
    let U := product L X
    let V := product L Y
    letI : UCompactlyGeneratedSpace.{0} U := prodCG L X
    letI : UCompactlyGeneratedSpace.{0} V := prodCG L Y
    letI := prodCG U V
    apply continuous_kprod_lift_left (smashQ L X)
    apply continuous_kprod_lift_right (smashQ L Y)
    have hx := (rawPair L X).comp (rawPair U V).fst
    have hy := (rawPair L Y).comp (rawPair U V).snd
    have tx : Continuous (fun p : product U V => p.1.1.down) :=
      continuous_uliftDown.comp hx.fst
    have ty : Continuous (fun p : product U V => p.2.1.down) :=
      continuous_uliftDown.comp hy.fst
    exact (smashQ L (A.val.level (a+b))).continuous.comp (mkPair
      (continuous_uliftUp.comp (tx.min ty)) ((F.cont a b).comp (mkPair hx.snd hy.snd)))
  left a b y := by
    obtain ⟨y,rfl⟩ := (smashQ L (A.val.level b)).surjective y
    exact rawL F a b (L.point,_) y (.inl rfl)
  right a b x := by
    obtain ⟨x,rfl⟩ := (smashQ L (A.val.level a)).surjective x
    exact rawR F a b x (L.point,_) (.inl rfl)
  nat := by
    intro a b c e i j x y
    obtain ⟨x,rfl⟩ := (smashQ L (A.val.level a)).surjective x
    obtain ⟨y,rfl⟩ := (smashQ L (A.val.level b)).surjective y
    exact congrArg (smashPoint L _ ⟨min x.1.down y.1.down⟩) (F.nat i j x.2 y.2)
end

variable {A B X Y T : Sp.{0}} {Idx κ : Type}
def Joint (u : Idx → (A ⟶ X)) : Prop :=
  ∀ {T : Sp.{0}} {f g : X ⟶ T}, (∀ i, u i ≫ f = u i ≫ g) → f = g

lemma tags (A : Sp.{0}) : Joint (tag A) := by
  intro T f g e
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro x
  obtain ⟨⟨⟨t⟩,y⟩,rfl⟩ := (smashQ L (A.val.level n)).surjective x
  exact congrArg (fun k : A ⟶ T => (show Map _ _ from k).level n y) (e t)

lemma Joint.right (h : Coherent d s) {u : Idx → (A ⟶ X)} (hu : Joint u)
    (Y : Sp.{0}) : Joint (fun i => u i ▷ Y) := by
  intro T f g e
  obtain ⟨R,adj,_⟩ := h.2.2.2.2.2.2 Y
  apply (adj.homEquiv X T).injective
  apply hu
  intro i
  rw [← adj.homEquiv_naturality_left,← adj.homEquiv_naturality_left]
  exact congrArg (adj.homEquiv A T) (e i)

lemma Joint.left (h : Coherent d s) {u : Idx → (A ⟶ X)} (hu : Joint u)
    (Y : Sp.{0}) : Joint (fun i => Y ◁ u i) := by
  intro T f g e
  apply (cancel_epi (β_ X Y).hom).mp
  apply hu.right h Y
  intro i
  rw [BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_left_assoc,e i]

lemma Joint.tensor (h : Coherent d s) {u : Idx → (A ⟶ X)} {v : κ → (B ⟶ Y)}
    (hu : Joint u) (hv : Joint v) :
    Joint (fun p : Idx × κ => u p.1 ⊗ₘ v p.2) := by
  intro T f g e
  apply hu.right h Y
  intro i
  apply hv.left h A
  intro j
  simpa only [tensorHom_def',Category.assoc] using e (i,j)

variable [MonObj A] (d)
abbrev mul (A : Sp.{0}) [MonObj A] : obj A ⊗ obj A ⟶ obj A :=
  Convolution.liftPair (d _ _) (pairs (postPair (pairing (d A A)) (show Map _ _ from μ[A])))

variable {d}
lemma tagMul (h : Coherent d s) (t u : I) :
    (tag A t ⊗ₘ tag A u) ≫ mul d A = μ[A] ≫ tag A (min t u) := by
  apply Convolution.extP (d _ _)
  intro a b x y
  change (Convolution.liftPair (d _ _) (pairs (postPair (pairing (d A A))
    (show Map _ _ from μ[A])))).level _
      ((show Map _ _ from (tag A t ⊗ₘ tag A u)).level _ ((d A A).p a b x y)) = _
  rw [h.2.2.1 _ _ _ _ (orthTag intervalObj A ⟨t⟩) (orthTag intervalObj A ⟨u⟩),
    Convolution.liftP]
  rfl

@[instance_reducible] def ring (A : Sp.{0}) [MonObj A] (h : Coherent d s) :
    MonObj (obj A) where
  one := η[A] ≫ tag A 1
  mul := mul d A
  one_mul := by
    apply Joint.left h (tags A) _
    intro t
    rw [leftUnitor_naturality,← MonObj.one_mul A]
    simp only [← id_tensorHom,← tensorHom_id,tensorHom_comp_tensorHom_assoc,
      Category.comp_id,Category.id_comp,Category.assoc]
    have e := congrArg (fun f => (η[A] ⊗ₘ 𝟙 A) ≫ f) (tagMul (A := A) h 1 t)
    rw [tensorHom_comp_tensorHom_assoc,Category.id_comp,min_eq_right (show t ≤ 1 from le_top)] at e
    exact e
  mul_one := by
    apply Joint.right h (tags A) _
    intro t
    rw [rightUnitor_naturality,← MonObj.mul_one A]
    simp only [← id_tensorHom,← tensorHom_id,tensorHom_comp_tensorHom_assoc,
      Category.comp_id,Category.id_comp,Category.assoc]
    have e := congrArg (fun f => (𝟙 A ⊗ₘ η[A]) ≫ f) (tagMul (A := A) h t 1)
    rw [tensorHom_comp_tensorHom_assoc,Category.id_comp,min_eq_left (show t ≤ 1 from le_top)] at e
    exact e
  mul_assoc := by
    apply Joint.tensor h (Joint.tensor h (tags A) (tags A)) (tags A)
    rintro ⟨⟨t,u⟩,v⟩
    have e := congrArg (fun f => (μ[A] ⊗ₘ 𝟙 A) ≫ f) (tagMul (A := A) h (min t u) v)
    have e' := congrArg (fun f => (𝟙 A ⊗ₘ μ[A]) ≫ f) (tagMul (A := A) h t (min u v))
    simp only [tensorHom_comp_tensorHom_assoc,Category.id_comp] at e e'
    simp only [← tensorHom_id,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
      Category.comp_id,tagMul h,associator_naturality_assoc]
    rw [e,e',tensorHom_id,id_tensorHom,MonObj.mul_assoc_assoc,min_assoc]

theorem comm (A : Sp.{0}) [MonObj A] [IsCommMonObj A] (h : Coherent d s) :
    letI := ring A h
    IsCommMonObj (obj A) := by
  letI := ring A h
  constructor
  change (β_ _ _).hom ≫ mul d A = mul d A
  apply Joint.tensor h (tags A) (tags A)
  rintro ⟨t,u⟩
  rw [BraidedCategory.braiding_naturality_assoc,tagMul h,tagMul h,
    IsCommMonObj.mul_comm_assoc,min_comm]

theorem strict (A : Sp.{0}) [MonObj A] (h : Coherent d s) :
    letI := ring A h
    IsMonHom (tag A 1) := by
  letI := ring A h
  refine ⟨rfl,?_⟩
  change μ[A] ≫ tag A 1 = (tag A 1 ⊗ₘ tag A 1) ≫ mul d A
  rw [tagMul h,min_self]

open Attachment
variable (s A S)
def attach (q : ℕ) : BasedMap (Attachment.Y q) ((obj A).val.level 1) := by
  let f : Attachment.Raw → smash L (A.val.level 1) := Sum.elim
    (fun p => smashPoint L _ ⟨p.1⟩ (Extension.unitCircle s A p.2))
    (fun _ => (smash L (A.val.level 1)).point)
  have hf : Continuous f := by
    let B := based (ULift.{0} Bool) (ULift.up false)
    let : CompactSpace B := inferInstanceAs (CompactSpace (ULift.{0} Bool))
    let : T2Space B := inferInstanceAs (T2Space (ULift.{0} Bool))
    let : T2Space K := JointGeometry.RelativeExcision.SuspensionPairs.suspension_t2 B
    let : CompactSpace K := by
      change CompactSpace (suspension B)
      exact isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
    apply continuous_sum_dom.mpr
    exact ⟨(smashQ L _).continuous.comp (mkPair (continuous_uliftUp.comp continuous_fst)
      ((Extension.unitCircle s A).hom.continuous.comp continuous_snd)),continuous_const⟩
  refine ⟨⟨Quot.lift f ?_,continuous_quot_lift _ hf⟩,rfl⟩
  intro x y e
  cases e with
  | glue x => exact smashBase (.inl rfl)
  | base t => exact smashBase (.inr (Extension.unitCircle s A).point_eq)

variable {s} [IsCommMonObj A]
def model (h : Coherent d s) : Extension.Model s A S where
  X := obj A
  mon := ring A h
  comm := comm A h
  k := tag A 1
  hom := strict A h
  attach q _ := attach s A q
  edge _ _ := rfl

theorem base (h : Coherent d s) (n : ℕ) :
    IsEmbedding ((Extension.incl d s A S).level n).hom := by
  apply IsEmbedding.of_comp ((Extension.incl d s A S).level n).hom.continuous
    (Extension.ev_cont d (model S A h) n)
  exact LevelModel.coneEmbed _ (A.property.convenient n)

end Cone

namespace Extension
variable (d s) (A : Sp.{0}) [MonObj A] (S : Submonoid ℤ)

lemma step_hep_of_le (r n : ℕ) (hn : n ≤ r) :
    StableConesSpec.hep ((step d s A S r).level n) := by
  intro Z _ g H start _
  let inv := (atBound d s A S r n hn).comp ((toRing d s A S (r+1)).level n)
  refine ⟨⟨fun p => H (p.1,inv p.2),
    H.continuous.comp (continuous_fst.prodMk (inv.hom.continuous.comp continuous_snd))⟩,?_,?_⟩
  · intro y
    exact start (inv y)
  · intro t x
    rfl

lemma trivial_quotient_of_le (r n : ℕ) (hn : n ≤ r) :
    Subsingleton (StableConesSpec.quotientSpace ((step d s A S r).level n)) := by
  constructor
  rintro ⟨x⟩ ⟨y⟩
  let inv := (atBound d s A S r n hn).comp ((toRing d s A S (r+1)).level n)
  exact Quot.sound ⟨⟨inv x,rfl⟩,⟨inv y,rfl⟩⟩

variable {d s} [IsCommMonObj A]
theorem remaining (h : Coherent d s) (p : ℕ) (hp : p.Prime)
    (extension : ∀ r n, r < n →
      StableConesSpec.hep ((step d s A (LocalizationSpec.away p hp) r).level n))
    (quotient : ∀ r, Torsion (LocalizationSpec.away p hp)
      (StableCones.strictCofiber (restriction.map (step d s A (LocalizationSpec.away p hp) r)).hom)) :
    ∃ (R : Sp.{0}) (_ : MonObj R) (_ : IsCommMonObj R) (k : A ⟶ R),
      IsMonHom k ∧ ∀ j : ℤ, IsLocalizedModule (LocalizationSpec.away p hp)
        (((stableGroupFunctor j).map (restriction.map k)).hom.toIntLinearMap) := by
  apply ofLayers h A p hp
  refine ⟨Cone.base _ _ h,?_,quotient⟩
  intro r n
  rcases le_or_gt n r with e|e
  · exact step_hep_of_le _ _ _ _ r n e
  · exact extension r n e


omit [IsCommMonObj A] in
lemma interpret_free (h : Coherent d s) {n : ℕ} (w : Word A S n) :
    interpret d (free A S h) w = wordClass (d := d) (s := s) w := by
  letI := ring A S h
  have e : 𝟙 (obj d s A S) = pr d (free A S h) :=
    unique (free A S h) h (𝟙 (obj d s A S)) rfl (fun _ _ => rfl)
  exact congrArg (fun f : obj d s A S ⟶ (free A S h).X =>
    (show Map _ _ from f).level n (wordClass (d := d) (s := s) w)) e.symm

def filtered (h : Coherent d s) : FilteredFree d s A S where
  model := free A S h
  initial N := by
    letI := ring A S h
    refine ⟨pr d N, ⟨projection_strict N h, incl_pr d N, projection_attach (d := d) N⟩, ?_⟩
    rintro f ⟨hf,ho,ha⟩
    exact unique N h f ho ha
  F := stage d s A S
  inc := toRing d s A S
  step := step d s A S
  compat _ := rfl
  injective _ _ := forget_inj
  image r n x := by
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨w,hw,he⟩ := (show Part d s A S r n from y).property
      exact ⟨w,hw,(interpret_free A S h w).trans he⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(show Part d s A S r n from ⟨_,w,hw,(interpret_free A S h w).symm⟩),rfl⟩
  subspace r n := by
    intro B _ _ f hf
    exact part_cont (d := d) (s := s) (A := A) (S := S) (r := r) (n := n) (f := f) hf

theorem filteredFree (d : ∀ X Y : Sp.{0}, Day X Y (X ⊗ Y))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (h : Coherent d s) (A : Sp.{0}) [MonObj A] [IsCommMonObj A]
    (p : ℕ) (hp : p.Prime) :
    ∃ G : FilteredFree d s A (LocalizationSpec.away p hp),
      (∀ r, Torsion (LocalizationSpec.away p hp)
        (convenientMappingCofiber (restriction.map (G.step r))).obj) →
      ∀ j : ℤ, IsLocalizedModule (LocalizationSpec.away p hp)
        (((stableGroupFunctor j).map (restriction.map G.model.k)).hom.toIntLinearMap) := by
  let T := LocalizationSpec.away p hp
  refine ⟨filtered A T h, ?_⟩
  intro cones
  refine localized h A p hp ?_ ?_
  · intro j
    letI := stageZero_iso h (Cone.base T A h)
    exact equivIso ((stableGroupFunctor j).map (restriction.map
      (show A ⟶ stage d s A T 0 from intoStage d s A T 0)))
  · intro j r
    exact ofTorsionCone (restriction.map (step d s A T r)) (cones r) j

end Extension
end IndexGeometry.TOP05.StrictBordismLocalization

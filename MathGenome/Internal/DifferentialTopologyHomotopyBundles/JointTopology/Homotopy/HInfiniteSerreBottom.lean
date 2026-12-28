import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberSystem
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HInfiniteSerreBottom
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open P202Specs.SingularChains P202Specs.UniversalCoefficientsHomology
open P202.SingularDegreeZero P202Specs.SingularDegreeZero
universe u v w
namespace JointTopology.Homotopy.HInfiniteSerre
open HSerreH HFiberSystem.Spec HReplacements.Spec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

private lemma cancelLeft {C : Type*} [Category* C] {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ D) [IsIso f] [IsIso h] (e : f ≫ g = h) :
    IsIso g := by
  rw [show g = inv f ≫ h by rw [← e, IsIso.inv_hom_id_assoc]]
  infer_instance

variable (M : Type v) [AddCommGroup M]
local instance : HasCoproducts.{u} (ModuleCat.{max v u} ℤ) :=
  hasCoproducts_shrink.{u, max v u}

private def tc (X : TopCat.{u}) :=
  ((tensorFunctor ℤ M).mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex ℤ ℤ X)

private def tensorIso (X : TopCat.{u}) : tc M X ≅ complex ℤ M X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (tensorEquiv ℤ M X n).toModuleIso) (by
      intro i j hij
      obtain rfl : j+1 = i := hij
      exact ModuleCat.hom_ext (LinearMap.ext fun x =>
        (P202.SingularChains.tensorEquiv_boundary ℤ M X j x).symm))

-- A point class is inverse to the augmentation in a path-connected space.
private lemma hzero {X Y : TopCat.{u}} [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : X ⟶ Y) : IsIso ((H M 0).map f) := by
  let R := coefficientModule.{0,v,u} ℤ M
  let g := TopCat.toSSet.map f
  have hi : IsIso (SSet.homologyMap g R 0) := by
    let x := (simplexEquiv X 0).symm (ContinuousMap.const _ (Classical.arbitrary X))
    let pt (Z : TopCat.{u}) (z : Simplex Z 0) :=
      ((TopCat.toSSet.obj Z).chainComplex R).liftCycles
        (k := (TopCat.toSSet.obj Z).ιChainComplex z) 0 (by simp) (by simp) ≫
        ((TopCat.toSSet.obj Z).chainComplex R).homologyπ 0
    have aux (Z : TopCat.{u}) [PathConnectedSpace Z] (z : Simplex Z 0) :
        IsIso (pt Z z) := by
      have e : pt Z z = inv (TopCat.singularHomology₀ε Z R) := by
        apply IsIso.eq_inv_of_inv_hom_id
        unfold pt
        rw [Category.assoc]
        exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε _ _ z
      rw [e]
      infer_instance
    have hx := aux X x
    have hy := aux Y (g.app _ x)
    refine cancelLeft (pt X x) _ (pt Y (g.app _ x)) ?_
    simp [pt, SSet.homologyMap]
  have hc : IsIso (homologyMap (chainMap ℤ M f) 0) := by
    let e := libraryChainIso ℤ M
    have he : (e X).hom ≫ chainMap ℤ M f = SSet.chainComplexMap g R ≫ (e Y).hom := by
      apply HomologicalComplex.Hom.ext
      funext n
      exact ((coproductFinsuppNatIso ℤ M).hom.naturality (g.app _)).symm
    exact cancelLeft (homologyMap (e X).hom 0) _ (SSet.homologyMap g R 0 ≫
      homologyMap (e Y).hom 0) (by rw [← homologyMap_comp, he, homologyMap_comp])
  let t := ((tensorFunctor ℤ M).mapHomologicalComplex (ComplexShape.down ℕ)).map
    (chainMap ℤ ℤ f)
  have ht : (tensorIso M X).inv ≫ t = chainMap ℤ M f ≫ (tensorIso M Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact HomologicalComplex.Hom.ext (funext fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun x => P202.SingularChains.tensorEquiv_natural ℤ M f n x))
  exact cancelLeft (homologyMap (tensorIso M X).inv 0) (homologyMap t 0)
    (homologyMap (chainMap ℤ M f) 0 ≫ homologyMap (tensorIso M Y).inv 0)
    (by rw [← homologyMap_comp, ht, homologyMap_comp])

variable {B : TopCat.{u}} {r : Rules.{u,v}}
-- Composition and the identity law supplied by Rules give the chain inverse.
private lemma covInv {R : Type} [CommRing R] (r : Rules.{u,v}) {L N : System.{0,max u v} R B}
    (a : L ⟶ N) (b : N ⟶ L) (h : a ≫ b = 𝟙 _) :
    cov r (𝟙 (emptyPair B)) (K := N) (a ≫ (unitIso N).hom) ≫
      cov r (𝟙 (emptyPair B)) (K := L) (b ≫ (unitIso L).hom) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let P := emptyPair B
  have hc := (((r P L n).2 (𝟙 P) (B := N)).1 (a ≫ (unitIso N).hom)).2
    (𝟙 P) (E := L) (b ≫ (unitIso L).hom) x
  refine hc.trans ?_
  have eq : (a ≫ (unitIso N).hom) ≫
      Functor.whiskerLeft (FundamentalGroupoid.map (ContinuousMap.id B)) (b ≫ (unitIso L).hom) ≫
        (compIso (𝟙 B) (𝟙 B) L).hom = (unitIso L).hom := by
    apply NatTrans.ext
    funext z
    exact congrArg (fun t : L ⟶ L => t.app z) h
  exact (congrArg (fun t : L ⟶ pullback (𝟙 B) L =>
    relativePush (𝟙 P) (K := L) t n x) eq).trans ((r P L n).1.2.2.2.2.1 x)

private lemma covIso {R : Type} [CommRing R] (r : Rules.{u,v}) {L N : System.{0,max u v} R B}
    (a : L ⟶ pullback (𝟙 B) N) (ha : ∀ z, IsIso (a.app z)) :
    IsIso (cov r (𝟙 (emptyPair B)) (K := N) a) := by
  have : IsIso a := NatIso.isIso_of_isIso_app a
  let e := asIso a ≪≫ (unitIso N).symm
  have eq : a = e.hom ≫ (unitIso N).hom := by
    change a = (a ≫ (unitIso N).inv) ≫ (unitIso N).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [eq]
  exact ⟨⟨cov r (𝟙 (emptyPair B)) (K := L) (e.inv ≫ (unitIso L).hom),
    covInv (B := B) r e.hom e.inv e.hom_inv_id,
    covInv (B := B) r e.inv e.hom e.inv_hom_id⟩⟩

private lemma covZero {R : Type} [CommRing R] (r : Rules.{u,v}) (L : System.{0,max u v} R B)
    (h : ∀ z, Subsingleton (L.obj z)) (p : ℕ) :
    Subsingleton ((chains r (emptyPair B) L).homology p) := by
  have : ∀ s : Simplex B p, Subsingleton (LocalSystems.Fiber L s) := fun s => h _
  have : Subsingleton (Chain L p) := by unfold Chain; infer_instance
  have hz : Subsingleton (RelativeChain (emptyPair B) L p) :=
    (supported (emptyPair B) L p).mkQ_surjective.subsingleton
  have : Subsingleton ((chains r (emptyPair B) L).X p) := hz
  exact ModuleCat.subsingleton_of_isZero (ExactAt.of_isZero
    (K := chains r (emptyPair B) L) (i := p) (ModuleCat.isZero_of_subsingleton _)).isZero_homology

private lemma vanishLater (A : Pages.{w}) (p n : ℤ) (h : Subsingleton (A.E 2 p n))
    (k : ℤ) (hk : 2 ≤ k) : Subsingleton (A.E k p n) := by
  induction k, hk using Int.leInduction with
  | base => exact h
  | succ i hi ih => exact (A.onto i p n hi).subsingleton

-- No incoming differential can hit the bottom row. For the identity
-- fibration the targets of the outgoing differentials vanish as well.
private lemma rowStep (A : Pages.{w})
    (off : ∀ p n : ℤ, p < n → Subsingleton (A.E 2 p n))
    (n k : ℤ) (hk : 2 ≤ k) :
    ∃ e : A.E k n n ≃+ A.E (k+1) n n, ∀ x y, Steps A k n n x y → e x = y := by
  have := vanishLater A (n-k) (n-1) (off _ _ (by omega)) k hk
  let f : A.E k n n →+ A.E (k+1) n n :=
    (A.next k n n).comp (AddMonoidHom.codRestrict (AddMonoidHom.id _) (A.d k n n).ker
      (fun x => show A.d k n n x = 0 from Subsingleton.elim ..))
  have hs : ∀ x y, Steps A k n n x y ↔ f x = y := by
    intro x y
    constructor
    · rintro ⟨z,rfl,rfl⟩
      rfl
    · rintro rfl
      exact ⟨_,rfl,rfl⟩
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).2
    intro x hx
    have ex : ∀ t : A.E k (n+k-k) (n+1-1), Steps A k (n+k-k) (n+1-1) t 0 → t = 0 := by
      intro t ht
      obtain ⟨y,rfl⟩ := (A.exact k (n+k) (n+1) hk t).mp ht
      have := A.quadrant k (n+k) (n+1) hk (.inr (by omega))
      rw [Subsingleton.elim y 0, map_zero]
    rw [add_sub_cancel_right, add_sub_cancel_right] at ex
    exact ex x ((hs x 0).mpr hx)
  refine ⟨AddEquiv.ofBijective f ⟨inj,?_⟩, fun x y => (hs x y).mp⟩
  intro y
  obtain ⟨z,rfl⟩ := A.onto k n n hk y
  exact ⟨z.val,rfl⟩

-- Lift a source class back one page at a time. Only the target needs
-- a collapsing sequence, so no inverse is chosen on the source.
private lemma traceRow {A B : Pages.{w}} (f : PageMap A B)
    (off : ∀ p n : ℤ, p < n → Subsingleton (B.E 2 p n))
    (n k : ℤ) (hk : 2 ≤ k) :
    ∃ e : B.E 2 n n ≃+ B.E k n n, ∀ y : A.E k n n,
      ∃ z : ∀ i, A.E i n n, e (f.f 2 n n (z 2)) = f.f k n n y ∧ z k = y ∧
        ∀ i, 2 ≤ i → i < k → Steps A i n n (z i) (z (i+1)) := by
  classical
  induction k, hk using Int.leInduction with
  | base =>
    refine ⟨AddEquiv.refl _, fun y => ⟨Function.update (fun i => (0 : A.E i n n)) 2 y,
      ?_, Function.update_self .., fun i hi h => by omega⟩⟩
    rw [Function.update_self]; rfl
  | succ k hk ih =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨d,hd⟩ := rowStep B off n k hk
    refine ⟨e.trans d, fun y => ?_⟩
    obtain ⟨x,hx⟩ := A.onto k n n hk y
    obtain ⟨z,hz,hkz,t⟩ := he x.val
    refine ⟨Function.update z (k+1) y, ?_, Function.update_self .., ?_⟩
    · rw [Function.update_of_ne (by omega : (2:ℤ) ≠ k+1), AddEquiv.trans_apply,hz]
      exact hd _ _ (f.step k n n hk _ _ ⟨x,rfl,hx⟩)
    · intro i hi hi'
      rw [Function.update_of_ne (ne_of_lt hi')]
      by_cases h : i = k
      · subst i
        rw [Function.update_self,hkz]
        exact ⟨x,rfl,hx⟩
      rw [Function.update_of_ne (by omega : i+1 ≠ k+1)]
      exact t i hi (by omega)

-- The lower filtration pieces vanish successively, starting at column zero.
private lemma finalRow {A : Pages.{w}} {T : ℤ → ModuleCat.{w} ℤ}
    (a : Abutment A T) (off : ∀ p n : ℤ, p < n → Subsingleton (A.E 2 p n))
    (n : ℤ) (hn : 0 ≤ n) :
    ∃ e : A.E (n+2) n n ≃+ T n, ∀ y, e (a.gr n n y) = y.val := by
  have low (p : ℤ) (hp : p < n) (x : T n) (hx : x ∈ a.F p n) : x = 0 := by
    by_cases h : p < 0
    · rwa [a.below p n h, AddSubgroup.mem_bot] at hx
    induction p, show 0 ≤ p by omega using Int.leInduction with
    | base =>
      have := vanishLater A 0 n (off _ _ hp) (n+2) (by omega)
      have h' := (a.ker 0 n hn ⟨x,hx⟩).mp (Subsingleton.elim ..)
      rwa [a.below _ n (by omega), AddSubgroup.mem_bot] at h'
    | succ p hp' ih =>
      have := vanishLater A (p+1) n (off _ _ hp) (n+2) (by omega)
      have h' := (a.ker (p+1) n hn ⟨x,hx⟩).mp (Subsingleton.elim ..)
      simp only [add_sub_cancel_right] at h'
      exact ih (by omega) h' (by omega)
  have inj : Function.Injective (a.gr n n) := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    exact Subtype.ext (low _ (by omega : n-1 < n) _ ((a.ker n n hn x).mp hx))
  let d := AddEquiv.ofBijective (a.gr n n) ⟨inj,a.onto n n hn⟩
  let c := AddEquiv.ofBijective (a.F n n).subtype
    ⟨Subtype.val_injective,fun x => ⟨⟨x,by rw [a.full n n hn le_rfl]; trivial⟩,rfl⟩⟩
  refine ⟨d.symm.trans c, fun y => ?_⟩
  change c (d.symm (d y)) = _
  rw [d.symm_apply_apply]; rfl

private def ident (X : Fibration.{u}) : Fibration.{u} where
  B := X.B
  E := X.B
  s := ContinuousMap.id _
  serre := fun _ h _ w => ⟨h,fun x => (w x).symm,fun _ _ => rfl⟩

private def proj (X : Fibration.{u}) : Square X (ident X) :=
  ⟨X.s,ContinuousMap.id _,fun _ => rfl⟩

private instance oneFiber (X : Fibration.{u}) (b : X.B) :
    Unique (HFiberWeak.Spec.Fiber (ident X).s b) where
  default := HCG.forgetK.symm ⟨b,rfl⟩
  uniq x := HCG.forgetK.injective (Subtype.ext (HCG.forgetK x).property)

private lemma idZero (cmp : comparisonType.{u,v}) (X : Fibration.{u}) (b : X.B)
    (q : ℕ) (hq : q ≠ 0) :
    Subsingleton ((H M q).obj (TopCat.of (hofib (ident X).s b))) := by
  obtain ⟨j,_,hj⟩ := cmp _ (ident X).serre b
  have := (hj M q).1
  let Z := TopCat.of (HFiberWeak.Spec.Fiber (ident X).s b)
  let e := (tensorIso M Z) ≪≫ (libraryChainIso ℤ M Z).symm
  have hz : IsZero ((H M q).obj Z) :=
    ((HomologicalComplex.homologyFunctor _ _ q).mapIso e).isZero_iff.mpr
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        _ q (coefficientModule.{0,v,u} ℤ M) Z hq)
  exact ModuleCat.subsingleton_of_isZero ((asIso ((H M q).map (TopCat.ofHom j))).isZero_iff.mp hz)

private lemma projIso (cmp : comparisonType.{u,v}) (nat : naturalType.{u,v})
    (X : Fibration.{u}) (b : X.B) [PathConnectedSpace (HFiberWeak.Spec.Fiber X.s b)]
    (F : C(hofib X.s b,hofib (ident X).s b))
    (h : ∀ y, F y = image X.s (ident X).s (proj X).e (proj X).b (proj X).w y) :
    IsIso ((H M 0).map (TopCat.ofHom F)) := by
  obtain ⟨j,hj,ij⟩ := cmp _ X.serre b
  obtain ⟨i,hi,ii⟩ := cmp _ (ident X).serre b
  obtain ⟨F',G,hf,_,hw,_⟩ :=
    nat X.s (ident X).s (proj X).e (proj X).b (proj X).w
  have := (ij M 0).1
  have := (ii M 0).1
  have := hzero M (TopCat.ofHom (G b))
  refine cancelLeft ((H M 0).map (TopCat.ofHom j)) _
    ((H M 0).map (TopCat.ofHom (G b)) ≫ (H M 0).map (TopCat.ofHom i)) ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (H M 0).map
  rw [show F = F' b by ext y; exact (h y).trans (hf b y).symm]
  exact congrArg TopCat.ofHom (hw b j i hj hi)

variable {M}
private lemma offRow (cmp : comparisonType.{u,v}) (X : Fibration.{u})
    (S : Sequence M (ident X) r) (p n : ℤ) (h : p < n) :
    Subsingleton (S.pages.E 2 p n) := by
  by_cases hp : p < 0
  · exact S.pages.quadrant _ _ _ le_rfl (.inl hp)
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
  let q := (n-i).toNat
  have he : n = (i : ℤ) + q := by unfold q; omega
  have hz : ∀ z, Subsingleton ((system (S.act q)).obj z) :=
    fun z => idZero M cmp X z.as q (by unfold q; omega)
  have := covZero r _ hz i
  rw [he]
  exact (S.second i q).injective.subsingleton

private lemma bottomMap (cmp : comparisonType.{u,v}) (nat : naturalType.{u,v})
    {X : Fibration.{u}} (hc : ∀ b, PathConnectedSpace (HFiberWeak.Spec.Fiber X.s b))
    (S : Sequence M X r) (U : Sequence M (ident X) r)
    (f : PageMap S.pages U.pages) (hf : Natural S U (proj X) f) (n : ℕ) :
    Function.Bijective (f.f 2 n n) := by
  obtain ⟨F,a,hF,ha,he⟩ := hf.2.2 0
  have hi : ∀ z, IsIso (a.app z) := by
    rintro ⟨b⟩
    rw [ha]
    have := hc b
    exact projIso M cmp nat X b (F b) (hF b)
  have hi' := covIso (B := X.B) r (L := system (S.act 0)) (N := system (U.act 0)) a hi
  let m := cov r (P := emptyPair X.B) (Q := emptyPair (ident X).B) (baseMap (B := X.B) (Y := (ident X).B) (proj X).b)
    (L := system (S.act 0)) (K := system (U.act 0)) a
  have : IsIso m := hi'
  let e := (S.second n 0).trans
    ((asIso (homologyMap m n)).toLinearEquiv.toAddEquiv.trans (U.second n 0).symm)
  have eq : ⇑(f.f 2 n ((n:ℤ)+(0:ℕ))) = ⇑e := by
    funext z
    exact (U.second n 0).eq_symm_apply.mpr (he n z)
  have h : Function.Bijective (f.f 2 n ((n:ℤ)+(0:ℕ))) := by rw [eq]; exact e.bijective
  rw [show (n:ℤ)+(0:ℕ) = (n:ℤ) by omega] at h
  exact h

private lemma assemble (cmp : comparisonType.{u,v}) (nat : naturalType.{u,v})
    {X : Fibration.{u}} (hc : ∀ b, PathConnectedSpace (HFiberWeak.Spec.Fiber X.s b))
    (S : Sequence M X r) (U : Sequence M (ident X) r)
    (f : PageMap S.pages U.pages) (hf : Natural S U (proj X) f) (n : ℕ) :
    Bottom S n := by
  have hn : 0 ≤ (n:ℤ) := by omega
  let b := AddEquiv.ofBijective _ (bottomMap cmp nat hc S U f hf n)
  obtain ⟨e,he⟩ := traceRow f (offRow cmp X U) n ((n:ℤ)+2) (by omega)
  obtain ⟨d,hd⟩ := finalRow U.abut (offRow cmp X U) n hn
  let c := b.trans (e.trans d)
  refine ⟨c, fun y => ?_⟩
  obtain ⟨z,hz,hy,hs⟩ := he (S.abut.gr n n y)
  refine ⟨z, c.eq_symm_apply.mpr ?_,hy,hs⟩
  let t : U.abut.F n n := ⟨_, hf.1 n n y.val y.property⟩
  change d (e (f.f 2 n n (z 2))) = _
  rw [hz,hf.2.1 n n hn y t rfl,hd]
  rfl

/-- The bottom edge for arbitrary CW bases. The comparison uses only the
projection square and the given abutments at page n+2. -/
theorem bottomEdge : bottomStatement.{u,v} := by
  intro M _ r D maps _ X hc n
  obtain ⟨f,hf⟩ := maps (proj X)
  exact assemble HFiberSystem.comparison HFiberSystem.natural hc _ _ f hf n

end JointTopology.Homotopy.HInfiniteSerre

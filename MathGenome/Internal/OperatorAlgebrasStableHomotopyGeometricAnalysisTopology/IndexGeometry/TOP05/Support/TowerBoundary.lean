import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableCones
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealizationFiber
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TowerBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ExactCouple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TowerSpheres
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TowerRealization

/-!
# Boundary of the product of relative tower classes

We work in finite windows of strict spectra. A cycle on page t+1 is
represented on the quotient by the stage t+1 steps above it. Projecting
the boundary of a product to the upper layer separates the two faces
of a pushout product (boxBoundary). Their contributions are identified
by the two one-variable rules in TensorBoundary.

To prove those rules we compare with cones via a common contractible
target and use the strict unit cone tensored with the source as a test.
The sphere calibration is adjusted in all integer degrees to this cone.
The sign comes from moving the suspension past the first input sphere.
-/

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.TowerBoundary
open TheoriesSpec AdamsSpec TowerSpec TowerRealizationSpec Couples Products TowerBoundarySpec
universe u
set_option maxHeartbeats 1600000

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X Y W : Ho.{u}} {D : Resolution F X}
  {G : Resolution F Y} {H : Resolution F W}
  {m : smash P X Y ⟶ W} {M : Models D} {L : Models G} {K : Models H}
  (S : SphereSystem P) (T : RealizedPairing M L K m)
  (h : Laws M) (i : Laws L) (k : Laws K)

abbrev NaturalLayers (F : Fiber P R) (X Y W : Ho.{u}) :=
  ∀ (p q : ℕ) (n l : ℤ), group (layer F X p) (-n) →+
    group (layer F Y q) (-l) →+ group (layer F W (p+q)) (-(n+l))

def extend (v : NaturalLayers F X Y W) :
    Layers (couple M h) (couple L i) (couple K k) := by
  intro p q n l a b ha hb
  subst a b
  cases p with
  | negSucc => exact 0
  | ofNat p =>
    cases q with
    | negSucc => exact 0
    | ofNat q => exact v p q n l

lemma evalComp {U V A : Ho.{u}} (d : ℤ) (f : U ⟶ V) (g : V ⟶ A) (x : group U d) :
    (homotopy d).map (f ≫ g) x = (homotopy d).map g ((homotopy d).map f x) := by
  rw [Functor.map_comp]
  rfl

lemma represents (sm : smashPairings.{u}) :
    ∃ μ, Represents S T h i k μ := by
  let := P.derived
  choose v e using fun (p q : ℕ) (n l : ℤ) =>
    sm P (S.universal (-n)) (S.universal (-l)) (T.q p q) (generator S n l)
  refine ⟨extend h i k v, ?_, ?_⟩
  · intro p q n l f g
    exact e p q n l f g
  · intro p q n l f g
    have a := e p q n l (f ≫ insert P R _) (g ≫ insert P R _)
    erw [← tensorHom_comp_tensorHom, Category.assoc, T.square, ← Category.assoc _ (T.w p q)] at a
    erw [evalComp _ f, evalComp _ g, evalComp _ _ (insert P R (stage F W (p+q)))] at a
    exact a

section Reduction
variable {C A B' : Couple.{u}} (μ : Layers C A B')

def Relative (t : ℕ) (p q n l : ℤ) (x : C.E p n) (y : A.E q l) : Prop :=
  ∃ (w : C.D (p+1+t) (n+1)) (v : A.D (q+1+t) (l+1))
    (z : B'.D (p+q+1+t) (n+l+1)),
    Down C (n+1) (p+1) (p+1+t) w (Couples.k C p n x) ∧
    Down A (l+1) (q+1) (q+1+t) v (Couples.k A q l y) ∧
    Down B' (n+l+1) (p+q+1) (p+q+1+t) z
      (Couples.k B' (p+q) (n+l) (μ p q n l _ _ rfl rfl x y)) ∧
    B B' t (p+q+1+t) (n+l+1) (j B' _ _ z -
      (μ (p+1+t) q (n+1) l _ _ (by omega) (by omega) (j C _ _ w) y +
       sign n (μ p (q+1+t) n (l+1) _ _ (by omega) (by omega) x (j A _ _ v))))

lemma relativeZero (t : ℕ) (p q n l : ℤ) (x : C.E p n) (y : A.E q l)
    (hx : Z C t p n x) (hy : Z A t q l y) (e : x = 0 ∨ y = 0) :
    Relative μ t p q n l x y := by
  rcases e with rfl | rfl
  · obtain ⟨v,hv⟩ := hy
    refine ⟨0,v,0,?_,hv,?_,?_⟩
    · rw [map_zero]; exact Down.zero _ _ (by omega)
    · simp only [map_zero,AddMonoidHom.zero_apply]; exact Down.zero _ _ (by omega)
    · simpa [sign] using (Bzero (C := B') (t := t) (p := p+q+1+t) (n := n+l+1))
  · obtain ⟨w,hw⟩ := hx
    refine ⟨w,0,0,hw,?_,?_,?_⟩
    · rw [map_zero]; exact Down.zero _ _ (by omega)
    · simp only [map_zero]; exact Down.zero _ _ (by omega)
    · simpa [sign] using (Bzero (C := B') (t := t) (p := p+q+1+t) (n := n+l+1))

lemma ofRelative (r : ∀ (t : ℕ) (p q n l : ℤ) (x : C.E p n) (y : A.E q l),
    Z C t p n x → Z A t q l y → Relative μ t p q n l x y) : Lifts μ := by
  intro t p q n l a b u v c ha hb hu hv hc x y hx hy
  subst a b u v c
  obtain ⟨w,v,z,hw,hv,hz,d,hd,ed⟩ := r t p q n l x y hx hy
  refine ⟨w,v,z-d,hw,hv,?_,?_⟩
  · rw [show p+q+1+(t : ℤ)-t = p+q+1 by omega] at hd
    simpa only [sub_zero] using hz.sub hd
  · rw [map_sub,ed,sub_sub_cancel]
end Reduction

variable {S T h i k} {μ : Layers (couple M h) (couple L i) (couple K k)}

lemma liftsOfPositive
    (r : ∀ (t p q : ℕ) (n l : ℤ) (x : (couple M h).E p n) (y : (couple L i).E q l),
      Z (couple M h) t p n x → Z (couple L i) t q l y → Relative μ t p q n l x y) :
    Lifts μ := by
  apply ofRelative
  rintro t (p|p) (q|q) n l x y hx hy
  · exact r t p q n l x y hx hy
  · exact relativeZero μ _ _ _ _ _ x y hx hy (.inr (show (y : ULift (Fin 1)) = 0 from
      @Subsingleton.elim (ULift.{u} (Fin 1)) _ _ _))
  · exact relativeZero μ _ _ _ _ _ x y hx hy (.inl (show (x : ULift (Fin 1)) = 0 from
      @Subsingleton.elim (ULift.{u} (Fin 1)) _ _ _))
  · exact relativeZero μ _ _ _ _ _ x y hx hy (.inl (show (x : ULift (Fin 1)) = 0 from
      @Subsingleton.elim (ULift.{u} (Fin 1)) _ _ _))

/-- Algebra of a long cofiber. The two exactness conditions are used
to prescribe the boundary first and then correct the projected class. -/
structure Segment (C : Couple.{u}) (p b n : ℤ) where
  Q : Ab.{u}
  includeStage : C.D p n →+ Q
  restrict : Q →+ C.E p n
  δ : Q →+ C.D b (n+1)
  square : ∀ a, restrict (includeStage a) = j C p n a
  kills : ∀ a, δ (includeStage a) = 0
  natural : ∀ a, Down C (n+1) (p+1) b (δ a) (Couples.k C p n (restrict a))
  exact : ∀ w, Down C (n+1) p b w 0 → ∃ a, δ a = w

lemma Segment.represent {C : Couple.{u}} {p b n : ℤ} (J : Segment C p b n)
    (x : C.E p n) (w : C.D b (n+1))
    (hw : Down C (n+1) (p+1) b w (Couples.k C p n x)) :
    ∃ a, J.restrict a = x ∧ J.δ a = w := by
  have h0 := hw.step
  rw [(ki _).mpr ⟨x,rfl⟩] at h0
  obtain ⟨a,rfl⟩ := J.exact w h0
  have he : Couples.k C p n (x - J.restrict a) = 0 := by
    rw [map_sub,hw.unique (J.natural a),sub_self]
  obtain ⟨d,hd⟩ := (jk _).mp he
  refine ⟨J.includeStage d + a, ?_, ?_⟩
  · rw [map_add,J.square,hd,sub_add_cancel]
  · rw [map_add,J.kills,zero_add]

open OrthogonalSpec IndexGeometry.TOP05.Sequential
variable {N : ℕ} (U : Window M N)

/-- Composite of the strict stage inclusions inside a window. -/
def descend (p : ℕ) : ∀ b, p ≤ b → (U.A b ⟶ U.A p)
  | 0, h => eqToHom (by rw [show p = 0 by omega])
  | b+1, h => if e : p = b+1 then eqToHom (by rw [e])
              else U.i b ≫ descend p b (by omega)

lemma descend_refl (p : ℕ) : descend U p p le_rfl = 𝟙 _ := by
  cases p <;> simp [descend]

lemma descend_step (p b : ℕ) (e : p ≤ b) :
    descend U p (b+1) (by omega) = U.i b ≫ descend U p b e := by
  rw [descend,dite_eq_right (by omega)]

lemma descend_first (p b : ℕ) (e : p+1 ≤ b) :
    descend U p b (by omega) = descend U (p+1) b e ≫ U.i p := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases eq : p = b
    · subst b
      rw [descend_step U p p le_rfl,descend_refl,descend_refl,Category.id_comp,Category.comp_id]
    rw [descend_step U p b (by omega),descend_step U (p+1) b (by omega),
      ih (by omega),Category.assoc]

def stageIso (p : ℕ) (d : ℤ) :=
  ((piIso d).app (U.A p)).symm ≪≫ (homotopy d).mapIso (U.a p)

lemma descend_down (h : Laws M) (p b : ℕ) (e : p ≤ b) (hb : b ≤ N) (n : ℤ)
    (w : (stableGroupFunctor (-n)).obj (restriction.obj (U.A b))) :
    Down (couple M h) n p b ((stageIso U b (-n)).hom w)
      ((stageIso U p (-n)).hom
        ((stableGroupFunctor (-n)).map (restriction.map (descend U p b e)) w)) := by
  induction b with
  | zero =>
    have eq : p = 0 := by omega
    subst p
    rw [descend_refl,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
    exact .refl _ _
  | succ b ih =>
    by_cases eq : p = b+1
    · subst p
      rw [descend_refl,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
      exact .refl _ _
    have a := ih (by omega) (by omega)
      ((stableGroupFunctor (-n)).map (restriction.map (U.i b)) w)
    rw [descend_step U p b (by omega),Functor.map_comp,Functor.map_comp]
    apply a.snoc
    change (homotopy (-n)).map (down D b) ((stageIso U (b+1) (-n)).hom w) = _
    suffices (stageIso U (b+1) (-n)).hom ≫ (homotopy (-n)).map (down D b) =
        (stableGroupFunctor (-n)).map (restriction.map (U.i b)) ≫ (stageIso U b (-n)).hom from
      DFunLike.congr_fun (congrArg (fun f => ConcreteCategory.hom f) this) w
    simp only [stageIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc]
    erw [← Functor.map_comp,← U.arrow b (by omega),Functor.map_comp,
      ← Category.assoc,← Functor.comp_map,← (piIso (-n)).inv.naturality,Category.assoc]

open ConvolutionSpec OrthogonalComparison
abbrev π (d : ℤ) := restriction ⋙ stableGroupFunctor.{u} d

section StrictBoundary
variable {A B C : Sp.{u}} {f : A ⟶ B} {g : B ⟶ C} (a : Collapse f g)

def coneIso (d : ℤ) : (stableGroupFunctor d).obj (RealizationFiber.cf f) ≅ (π d).obj C :=
  letI : IsIso ((stableGroupFunctor d).map a.c) := a.iso d
  asIso ((stableGroupFunctor d).map a.c)

def δ (hs : HS.{u}) (d e : ℤ) (he : d = e+1) : (π d).obj C ⟶ (π e).obj A := by
  subst d
  exact (coneIso a (e+1)).inv ≫
    stablePiMap (convenientBoundary (restriction.map f)).hom (e+1) ≫
    (hs.choose (restriction.obj A).obj e).inv

lemma δ_exact (hs : HS.{u}) (d e : ℤ) (he : d = e+1) :
    Function.Exact ((π d).map g) (δ a hs d e he) ∧
    Function.Exact (δ a hs d e he) ((π e).map f) := by
  subst d
  obtain ⟨hs',_,hex⟩ := StableCones.exactness.{u}
  have hh : hs = hs' := Subsingleton.elim _ _
  subst hs'
  obtain ⟨_,h₁,h₂⟩ := (hex f).2 e
  let c := coneIso a (e+1)
  let r := stablePiMap (convenientCofiberInclusion (restriction.map f)).hom (e+1)
  let b := stablePiMap (convenientBoundary (restriction.map f)).hom (e+1) ≫
    (hs.choose (restriction.obj A).obj e).inv
  have hr : (π (e+1)).map g = r ≫ c.hom := by
    change (stableGroupFunctor (e+1)).map (restriction.map g) =
      (stableGroupFunctor (e+1)).map (convenientCofiberInclusion (restriction.map f)) ≫
        (stableGroupFunctor (e+1)).map a.c
    rw [← Functor.map_comp,a.inc]
  have inv (x : (π (e+1)).obj C) : c.hom (c.inv x) = x :=
    DFunLike.congr_fun (congrArg (fun f => ConcreteCategory.hom f) c.inv_hom_id) x
  have hom (x : (stableGroupFunctor (e+1)).obj (RealizationFiber.cf f)) : c.inv (c.hom x) = x :=
    DFunLike.congr_fun (congrArg (fun f => ConcreteCategory.hom f) c.hom_inv_id) x
  constructor
  · intro x
    rw [hr]
    change b (c.inv x) = 0 ↔ ∃ y, c.hom (r y) = x
    refine (h₁ (c.inv x)).trans ⟨?_,?_⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(congrArg (fun z => c.hom z) hy).trans (inv x)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,(hom _).symm⟩
  · intro x
    refine (h₂ x).trans ⟨?_,?_⟩
    · rintro ⟨y,hy⟩
      refine ⟨c.hom y,?_⟩
      change b (c.inv (c.hom y)) = x
      exact (congrArg (fun z => b z) (hom y)).trans hy
    · rintro ⟨y,hy⟩
      exact ⟨c.inv y,hy⟩
end StrictBoundary

open TowerRealization.FilteredSmash (cm_delta cm_collapse connecting collapseExists)
lemma δ_nat {A B C A' B' C' : Sp.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A' ⟶ B'} {g' : B' ⟶ C'} (a : Collapse f g) (a' : Collapse f' g')
    {x : A ⟶ A'} {y : B ⟶ B'} {z : C ⟶ C'}
    (s : f ≫ y = x ≫ f') (r : g ≫ z = y ≫ g')
    (hs : HS.{u}) (d e : ℤ) (he : d = e+1) :
    (π d).map z ≫ δ a' hs d e he = δ a hs d e he ≫ (π e).map x := by
  subst d
  apply (cancel_epi (coneIso a (e+1)).hom).mp
  have h : (coneIso a (e+1)).hom ≫ (π (e+1)).map z =
      (stableGroupFunctor (e+1)).map (RealizationFiber.cm s) ≫ (coneIso a' (e+1)).hom := by
    exact ((stableGroupFunctor (e+1)).map_comp a.c (restriction.map z)).symm.trans
      ((congrArg (stableGroupFunctor (e+1)).map (cm_collapse s a a' z r).symm).trans
        ((stableGroupFunctor (e+1)).map_comp _ _))
  change _ ≫ _ ≫ (coneIso a' (e+1)).inv ≫ connecting hs f' e =
    _ ≫ ((coneIso a (e+1)).inv ≫ connecting hs f e) ≫ _
  erw [← Category.assoc,h,Category.assoc,Iso.hom_inv_id_assoc,Category.assoc,
    Iso.hom_inv_id_assoc]
  exact cm_delta hs s e

def layerIso (p : ℕ) (d : ℤ) :=
  ((piIso d).app (U.B p)).symm ≪≫ (homotopy d).mapIso (U.b p)

lemma δ_window (p : ℕ) (hp : p < N) (d e : ℤ) (he : d = e+1) :
    (layerIso U p d).hom ≫ delta (M.cone p) M.hs M.e d e he =
      δ (U.collapse p hp) M.hs d e he ≫ (stageIso U (p+1) e).hom := by
  subst d
  apply (cancel_epi (coneIso (U.collapse p hp) (e+1)).hom).mp
  let a := U.collapse p hp
  change _ ≫ _ ≫ _ = _ ≫ ((coneIso a (e+1)).inv ≫ connecting M.hs (U.i p) e) ≫ _
  erw [Category.assoc (coneIso a _).inv,Iso.hom_inv_id_assoc]
  simp only [layerIso,stageIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,connecting]
  erw [Category.assoc _ ((homotopy (e+1)).map _), Category.assoc (stablePiMap _ _)]
  exact U.boundary p hp e

lemma π_project (p : ℕ) (hp : p < N) (d : ℤ) :
    (π d).map (U.p p) ≫ (layerIso U p d).hom =
    (stageIso U p d).hom ≫ (homotopy d).map (insert P R (stage F X p)) := by
  simp only [layerIso,stageIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc]
  erw [← Functor.map_comp,← U.proj p hp,Functor.map_comp,
    ← Category.assoc _ ((homotopy d).map _),← Functor.comp_map,
    ← (piIso d).inv.naturality,Category.assoc]

  rfl

structure Long (p b : ℕ) (e : p+1 ≤ b) where
  Q : Sp.{u}
  incl : U.A p ⟶ Q
  cof : letI := P.model; SmashSpec.cofiber (descend U p b (by omega)) incl
  collapse : Collapse (descend U p b (by omega)) incl
  res : Q ⟶ U.B p
  square : incl ≫ res = U.p p

open HomotopicalAlgebra
lemma descend_cof (p b : ℕ) (e : p ≤ b) (hb : b ≤ N) :
    letI := P.model; Cofibration (descend U p b e) := by
  let := P.model
  induction b with
  | zero =>
    have : p = 0 := by omega
    subst p; rw [descend_refl]; infer_instance
  | succ b ih =>
    by_cases eq : p = b+1
    · subst p; rw [descend_refl]; infer_instance
    rw [descend_step U p b (by omega)]
    have := ih (by omega) (by omega)
    have : Cofibration (U.i b) := (U.quotient b hb).2.1
    infer_instance

lemma longExists (p b : ℕ) (e : p+1 ≤ b) (hb : b ≤ N) :
    Nonempty (Long U p b e) := by
  let := P.model
  let := RealizationFiber.strictZeros.{u}
  obtain ⟨Q,g,hg⟩ := RealizationFiber.coExists _ (U.cof b)
    (descend_cof U p b (by omega) hb)
  obtain ⟨a⟩ := collapseExists P hg
  obtain ⟨r,hr⟩ := RealizationFiber.coDesc hg (U.p p) (by
    rw [descend_first U p b e,Category.assoc,
      RealizationFiber.coZero (U.quotient p (by omega)),Limits.comp_zero])
  exact ⟨⟨Q,g,hg,a,r,hr⟩⟩

section LongInterval
variable {U} {p b : ℕ} {e : p+1 ≤ b} (J : Long U p b e)
lemma Long.natural (hp : p < N) (n : ℤ) :
    ((π (-n)).map J.res ≫ (layerIso U p (-n)).hom) ≫
      delta (M.cone p) M.hs M.e (-n) (-(n+1)) (by omega) =
    δ J.collapse M.hs (-n) (-(n+1)) (by omega) ≫
      (π (-(n+1))).map (descend U (p+1) b e) ≫ (stageIso U (p+1) (-(n+1))).hom := by
  have eq := δ_nat J.collapse (U.collapse p hp)
    (x := descend U (p+1) b e) (y := 𝟙 _) (z := J.res)
    (by rw [Category.comp_id,descend_first U p b e]) (by rw [Category.id_comp,J.square])
    M.hs (-n) (-(n+1)) (by omega)
  erw [Category.assoc,δ_window U p hp,← Category.assoc,eq,Category.assoc]

lemma hom_inv_apply {A B : Ab.{u}} (a : A ≅ B) (x : B) : a.hom (a.inv x) = x :=
  DFunLike.congr_fun (congrArg (fun f => ConcreteCategory.hom f) a.inv_hom_id) x

lemma inv_hom_apply {A B : Ab.{u}} (a : A ≅ B) (x : A) : a.inv (a.hom x) = x :=
  hom_inv_apply a.symm x

def Long.segment (h : Laws M) (hb : b ≤ N) (n : ℤ) : Segment (couple M h) p b n where
  Q := (π (-n)).obj J.Q
  includeStage := ((stageIso U p (-n)).inv ≫ (π (-n)).map J.incl).hom
  restrict := ((π (-n)).map J.res ≫ (layerIso U p (-n)).hom).hom
  δ := (δ J.collapse M.hs (-n) (-(n+1)) (by omega) ≫ (stageIso U b (-(n+1))).hom).hom
  square x := by
    have eq : ((stageIso U p (-n)).inv ≫ (π (-n)).map J.incl) ≫
        ((π (-n)).map J.res ≫ (layerIso U p (-n)).hom) =
        (homotopy (-n)).map (insert P R (stage F X p)) := by
      erw [Category.assoc,← Category.assoc ((π (-n)).map _),← Functor.map_comp,J.square,
        π_project U p (by omega),Iso.inv_hom_id_assoc]
    exact DFunLike.congr_fun (congrArg (fun f => ConcreteCategory.hom f) eq) x
  kills x := by
    have eq := (δ_exact J.collapse M.hs (-n) (-(n+1)) (by omega)).1
    have h0 := (eq _).mpr ⟨(stageIso U p (-n)).inv x,rfl⟩
    exact (congrArg (fun z => (stageIso U b (-(n+1))).hom z) h0).trans (map_zero _)
  natural x := by
    have hd := descend_down U h (p+1) b e hb (n+1)
      (δ J.collapse M.hs (-n) (-(n+1)) (by omega) x)
    have he := DFunLike.congr_fun (congrArg (fun f => ConcreteCategory.hom f)
      (J.natural (by omega) n)) x
    exact (show ∀ y : (couple M h).D (p+1) (n+1), y = _ →
        Down (couple M h) (n+1) (p+1) b _ y from
      fun _ hy => hy.symm ▸ hd) _ he
  exact w hw := by
    let a := stageIso U b (-(n+1))
    let v := a.inv w
    have hd := descend_down U h p b (by omega) hb (n+1) v
    have h0 : (π (-(n+1))).map (descend U p b (by omega)) v = 0 := by
      have hw' : Down (couple M h) (n+1) p b (a.hom v) 0 := by
        erw [show a.hom v = w from hom_inv_apply a w]
        exact hw
      have hzero := hd.unique hw'
      let c := stageIso U p (-(n+1))
      exact (inv_hom_apply c _).symm.trans
        ((congrArg (fun z => c.inv z) hzero).trans (map_zero _))
    obtain ⟨x,hx⟩ := ((δ_exact J.collapse M.hs (-n) (-(n+1)) (by omega)).2 v).mp h0
    exact ⟨x,(congrArg (fun z => a.hom z) hx).trans (hom_inv_apply a w)⟩

end LongInterval
variable {U}
section LongProduct
open DerivedSmash TowerRealization.FilteredSmash
variable {V : Window L N} {O : Window K N} (pair : Strict T.toPair N U V O)

def cell (p q a : ℕ) (e : a = p+q) :
    letI := P.strict; U.A p ⊗ V.A q ⟶ O.A a :=
  letI := P.strict
  pair.f p q ≫ eqToHom (by rw [e])

lemma leftStep (p q a : ℕ) (e : a = p+q) (ha : a < N) :
    letI := P.strict
    U.i p ▷ V.A q ≫ cell pair p q a e =
      cell pair (p+1) q (a+1) (by omega) ≫ O.i a := by
  subst a
  let := P.strict
  unfold cell
  erw [eqToHom_refl,Category.comp_id,pair.fst p q ha,Category.assoc]

lemma rightStep (p q a : ℕ) (e : a = p+q) (ha : a < N) :
    letI := P.strict
    U.A p ◁ V.i q ≫ cell pair p q a e =
      cell pair p (q+1) (a+1) (by omega) ≫ O.i a := by
  subst a
  let := P.strict
  unfold cell
  erw [eqToHom_refl,Category.comp_id,pair.snd p q ha,eqToHom_refl,Category.comp_id]

lemma leftLong (p q b a : ℕ) (e : a = b+q) (hp : p ≤ b) (ha : a ≤ N) :
    letI := P.strict
    descend U p b hp ▷ V.A q ≫ pair.f p q =
      cell pair b q a e ≫ descend O (p+q) a (by omega) := by
  let := P.strict
  induction b generalizing a with
  | zero =>
    have : p = 0 := by omega
    subst p a
    erw [descend_refl,descend_refl,id_whiskerRight,Category.id_comp]
  | succ b ih =>
    by_cases eq : p = b+1
    · subst p a
      erw [descend_refl,descend_refl,id_whiskerRight,Category.id_comp]
    have h : a = b+q+1 := by omega
    subst h
    erw [descend_step U p b (by omega),comp_whiskerRight,Category.assoc,
      ih (b+q) rfl (by omega) (by omega),← Category.assoc,leftStep pair b q _ rfl (by omega),
      Category.assoc,descend_step O (p+q) (b+q) (by omega)]

lemma rightLong (p q b a : ℕ) (e : a = p+b) (hq : q ≤ b) (ha : a ≤ N) :
    letI := P.strict
    U.A p ◁ descend V q b hq ≫ pair.f p q =
      cell pair p b a e ≫ descend O (p+q) a (by omega) := by
  let := P.strict
  induction b generalizing a with
  | zero =>
    have : q = 0 := by omega
    subst q a
    erw [descend_refl,descend_refl,whiskerLeft_id,Category.id_comp]
  | succ b ih =>
    by_cases eq : q = b+1
    · subst q a
      erw [descend_refl,descend_refl,whiskerLeft_id,Category.id_comp]
    subst a
    erw [descend_step V q b (by omega),whiskerLeft_comp,Category.assoc,
      ih (p+b) rfl (by omega) (by omega),← Category.assoc,rightStep pair p b _ rfl (by omega),
      Category.assoc,descend_step O (p+q) (p+b) (by omega)]
    rfl

lemma longProduct (t p q : ℕ) (hn : p+q+1+t < N)
    (A : Long U p (p+1+t) (by omega)) (B : Long V q (q+1+t) (by omega))
    (C : Long O (p+q) (p+q+1+t) (by omega)) :
    letI := P.strict
    ∃ g : A.Q ⊗ B.Q ⟶ C.Q, (A.incl ⊗ₘ B.incl) ≫ g = pair.f p q ≫ C.incl ∧
      g ≫ C.res = (A.res ⊗ₘ B.res) ≫ pair.g p q := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  let := RealizationFiber.strictZeros.{u}
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  obtain ⟨g,hg,_⟩ := descendCell box A.cof B.cof C.cof (pair.f p q) _ _
    (leftLong pair p q (p+1+t) _ (by omega) (by omega) hn.le)
    (rightLong pair p q (q+1+t) _ (by omega) (by omega) hn.le)
  refine ⟨g,hg,?_⟩
  have := tensorEpi box A.cof B.cof
  apply (cancel_epi (A.incl ⊗ₘ B.incl)).mp
  erw [← Category.assoc,hg,Category.assoc,C.square,← Category.assoc _ (_ ⊗ₘ _),
    tensorHom_comp_tensorHom,A.square,B.square,pair.quot p q (by omega)]

end LongProduct

section Evaluation
open TowerRealization.FilteredSmash (tensorNat)
variable {A B C : Sp.{u}}

def strictEval (S : SphereSystem P) (a : cofObj P A) (b : cofObj P B)
    (g : (letI := P.strict; A ⊗ B) ⟶ C) (n l : ℤ)
    (x : S.S (-n) ⟶ orthQ.obj A) (y : S.S (-l) ⟶ orthQ.obj B) :=
  letI := P.derived
  ((piIso (-(n+l))).app C).hom
    ((homotopy (-(n+l))).map ((x ⊗ₘ y) ≫ (tensorComparison P a b).hom ≫ orthQ.map g)
      (generator S n l))

lemma π_eval {A B : Sp.{u}} {Z : Ho.{u}} {d : ℤ} (v : A ⟶ B)
    {Y : Ho.{u}} (z : group Y d) (f : Y ⟶ orthQ.obj A) (b : orthQ.obj B ≅ Z) :
    ((π d).map v ≫ (((piIso d).app B).symm ≪≫ (homotopy d).mapIso b).hom)
      (((piIso d).app A).hom ((homotopy d).map f z)) =
    (homotopy d).map (f ≫ orthQ.map v ≫ b.hom) z := by
  have e : ((piIso d).app A).hom ≫ (π d).map v ≫
      (((piIso d).app B).symm ≪≫ (homotopy d).mapIso b).hom =
      (homotopy d).map (orthQ.map v ≫ b.hom) := by
    simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Iso.app_hom,Iso.app_inv]
    erw [← Category.assoc,← (piIso d).hom.naturality, Category.assoc,
      Iso.hom_inv_id_app_assoc,Functor.map_comp]
    rfl
  rw [evalComp _ f]
  exact DFunLike.congr_fun (congrArg (fun g => ConcreteCategory.hom g) e) _

lemma strictEval_project (rep : Represents S T h i k μ)
    {V : Window L N} {O : Window K N} (pair : Strict T.toPair N U V O)
    (p q : ℕ) (hn : p+q < N)
    (a : cofObj P A) (b : cofObj P B) (g : (letI := P.strict; A ⊗ B) ⟶ C)
    (u : A ⟶ U.B p) (v : B ⟶ V.B q) (w : C ⟶ O.B (p+q))
    (hw : letI := P.strict; g ≫ w = (u ⊗ₘ v) ≫ pair.g p q)
    (n l : ℤ) (x : S.S (-n) ⟶ orthQ.obj A) (y : S.S (-l) ⟶ orthQ.obj B) :
    ((π (-(n+l))).map w ≫ (layerIso O (p+q) (-(n+l))).hom) (strictEval S a b g n l x y) =
    μ p q n l (p+q : ℕ) (n+l) (by omega) rfl
      ((homotopy _).map (x ≫ orthQ.map u ≫ (U.b p).hom) (S.a _))
      ((homotopy _).map (y ≫ orthQ.map v ≫ (V.b q).hom) (S.a _)) := by
  let := P.strict
  let := P.derived
  unfold strictEval layerIso
  erw [π_eval w (generator S n l),rep.raw]
  apply congrArg (fun r => (homotopy (-(n+l))).map r (generator S n l))
  erw [Category.assoc,Category.assoc,← Functor.map_comp_assoc,hw,Functor.map_comp,
    Category.assoc (orthQ.map _),← Category.assoc (tensorComparison P a b).hom,
    ← tensorNat P a b (U.cofB p) (V.cofB q),Category.assoc,pair.layers p q hn,
    ← tensorHom_comp_tensorHom,← tensorHom_comp_tensorHom,Category.assoc,Category.assoc]
  rfl
end Evaluation
lemma representStrict (S : SphereSystem P) {A : Sp.{u}} (d : ℤ) (x : (π d).obj A) :
    ∃ f : S.S d ⟶ orthQ.obj A, ((piIso d).app A).hom ((homotopy d).map f (S.a d)) = x := by
  obtain ⟨f,hf⟩ := (S.universal d (orthQ.obj A)).2 (((piIso d).app A).inv x)
  exact ⟨f,(congrArg (fun z => ((piIso d).app A).hom z) hf).trans (hom_inv_apply _ x)⟩

section Faces
open Limits DerivedSmash TowerRealization.FilteredSmash
attribute [local instance] RealizationFiber.strictZeros

lemma π_exact {A B C : Sp.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (a : Collapse f g) (d : ℤ) : Function.Exact ((π d).map f) ((π d).map g) := by
  obtain ⟨_,_,hex⟩ := StableCones.exactness.{u}
  obtain ⟨e,rfl⟩ : ∃ e : ℤ, d = e+1 := ⟨d-1,by omega⟩
  have H := ((hex f).2 e).1
  let c := coneIso a (e+1)
  let r := stablePiMap (convenientCofiberInclusion (restriction.map f)).hom (e+1)
  have hr : (π (e+1)).map g = r ≫ c.hom := by
    change (stableGroupFunctor (e+1)).map (restriction.map g) =
      (stableGroupFunctor (e+1)).map (convenientCofiberInclusion (restriction.map f)) ≫
        (stableGroupFunctor (e+1)).map a.c
    rw [← Functor.map_comp,a.inc]
  intro x
  rw [hr]
  change c.hom (r x) = 0 ↔ _
  refine Iff.trans ?_ (H x)
  constructor
  · intro h
    exact (inv_hom_apply c _).symm.trans ((congrArg (fun z => c.inv z) h).trans (map_zero _))
  · intro h
    exact (congrArg (fun z => c.hom z) h).trans (map_zero _)

/-- A pair of maps supported on opposite faces adds on stable groups.
Factor through a strict wedge and use the split cofiber sequence. -/
lemma splitSum {A X : Sp.{u}} (a : cofObj P A) {D E F : Sp.{u}}
    {i : D ⟶ E} {j : D ⟶ F} {u : E ⟶ X} {v : F ⟶ X}
    (s : IsPushout i j u v) (f g h : X ⟶ A)
    (hf : u ≫ f = u ≫ h) (hf0 : v ≫ f = 0)
    (hg0 : u ≫ g = 0) (hg : v ≫ g = v ≫ h) (d : ℤ) :
    (π d).map h = (π d).map f + (π d).map g := by
  let := P.model
  have ha : IsCofibrant A := a
  let m := initial.to A
  have co : SmashSpec.cofiber m (𝟙 A) :=
    ⟨(isCofibrant_iff_of_isInitial (𝟙 _) initialIsInitial).mpr (by infer_instance),by unfold m; infer_instance,_,initialIsInitial,𝟙 _,m,IsPushout.id_vert m⟩
  let t := IsPushout.of_hasPushout m m
  obtain ⟨p,hp,lp,rp⟩ := relative t ha co
  obtain ⟨q,hq,rq,lq⟩ := relative t.flip ha co
  obtain ⟨c⟩ := collapseExists P hq
  have ex := π_exact c d
  let k := t.desc (𝟙 A) (𝟙 A) rfl
  let l := pushout.inl m m
  let r := pushout.inr m m
  have lk : l ≫ k = 𝟙 A := t.inl_desc ..
  have rk : r ≫ k = 𝟙 A := t.inr_desc ..
  have zero : (π d).map (0 : A ⟶ A) = 0 := by
    rw [← lq,Functor.map_comp]
    ext x
    exact (ex _).mpr ⟨x,rfl⟩
  have decomp : (π d).map k = (π d).map p + (π d).map q := by
    have le : (π d).map l ≫ (π d).map k = 𝟙 _ := by rw [← Functor.map_comp,lk,CategoryTheory.Functor.map_id]
    have re : (π d).map r ≫ (π d).map k = 𝟙 _ := by rw [← Functor.map_comp,rk,CategoryTheory.Functor.map_id]
    have pe : (π d).map l ≫ (π d).map p = 𝟙 _ := by rw [← Functor.map_comp,lp,CategoryTheory.Functor.map_id]
    have qe : (π d).map r ≫ (π d).map q = 𝟙 _ := by rw [← Functor.map_comp,rq,CategoryTheory.Functor.map_id]
    have pz : (π d).map r ≫ (π d).map p = 0 := by rw [← Functor.map_comp,rp,zero]
    ext x
    let y := (π d).map q x
    have hy : (π d).map q (x - (π d).map r y) = 0 := by
      rw [map_sub,← ConcreteCategory.comp_apply,qe,ConcreteCategory.id_apply,sub_self]
    obtain ⟨z,hz⟩ := (ex _).mp hy
    have hx : x = (π d).map l z + (π d).map r y := (sub_eq_iff_eq_add.mp hz.symm)
    change (π d).map k x = (π d).map p x + y
    conv_lhs => rw [hx,map_add,← ConcreteCategory.comp_apply,le,← ConcreteCategory.comp_apply,re]
    conv_rhs => rw [hx,map_add,← ConcreteCategory.comp_apply,pe,← ConcreteCategory.comp_apply,pz]
    simp
  have w : i ≫ (u ≫ h) ≫ l = j ≫ (v ≫ h) ≫ r := by
    rw [← Category.assoc i,← Category.assoc j,← hf,← hg,← Category.assoc,s.w,
      Category.assoc j v f,hf0,← Category.assoc j v g,← s.w,Category.assoc i u g,hg0,comp_zero,comp_zero,zero_comp,zero_comp]
  let b := s.desc _ _ w
  have bk : b ≫ k = h := by
    apply s.hom_ext <;> unfold b
    · rw [← Category.assoc,s.inl_desc,Category.assoc,lk,Category.comp_id]
    · rw [← Category.assoc,s.inr_desc,Category.assoc,rk,Category.comp_id]
  have bp : b ≫ p = f := by
    apply s.hom_ext <;> unfold b
    · rw [← Category.assoc,s.inl_desc,Category.assoc,lp,Category.comp_id,hf]
    · rw [← Category.assoc,s.inr_desc,Category.assoc,rp,comp_zero,hf0]
  have bq : b ≫ q = g := by
    apply s.hom_ext <;> unfold b
    · rw [← Category.assoc,s.inl_desc,Category.assoc,lq,comp_zero,hg0]
    · rw [← Category.assoc,s.inr_desc,Category.assoc,rq,Category.comp_id,hg]
  rw [← bk,← bp,← bq,Functor.map_comp,Functor.map_comp,Functor.map_comp,decomp,Preadditive.comp_add]

/-- Project the boundary of a pushout product to the sum of the two faces.
The strict agreement on the overlap is used before applying stable groups. -/
lemma boxBoundary (P : Presentation.{u}) (hs : HS.{u})
    {A B C X Y Z D E F W : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C} {j : X ⟶ Y} {p : Y ⟶ Z}
    {k : D ⟶ E} {r : E ⟶ F} (o : Collapse k r) (w : D ⟶ W)
    (ha : letI := P.model; SmashSpec.cofiber i q)
    (hb : letI := P.model; SmashSpec.cofiber j p) (hw : cofObj P W) :
    letI := P.strict
    ∀ (f : B ⊗ Y ⟶ E) (g : C ⊗ Z ⟶ F) (a : A ⊗ Y ⟶ D) (b : B ⊗ X ⟶ D)
      (l : A ⊗ Z ⟶ W) (s : C ⊗ X ⟶ W),
      i ▷ Y ≫ f = a ≫ k → B ◁ j ≫ f = b ≫ k →
      (q ⊗ₘ p) ≫ g = f ≫ r → i ▷ X ≫ b = A ◁ j ≫ a →
      A ◁ p ≫ l = a ≫ w → q ▷ X ≫ s = b ≫ w →
      ∃ (c : Collapse (i ▷ Z) (q ▷ Z)) (c' : Collapse (C ◁ j) (C ◁ p)),
        ∀ (d e : ℤ) (he : d = e+1),
        (π d).map g ≫ δ o hs d e he ≫ (π e).map w =
          (δ c hs d e he ≫ (π e).map l) + (δ c' hs d e he ≫ (π e).map s) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  intro f g a b l s hl hr hg eq al bs
  let z : (curriedTensor Sp.{u}).PushoutObjObj i j := .ofHasPushout ..
  have h1 := (DerivedSmash.exactness box).1
  have hB := ha.2.1
  have hY := hb.2.1
  have by0 := isCofibrant_of_cofibration i (hX := ha.1)
  have yy := isCofibrant_of_cofibration j (hX := hb.1)
  obtain ⟨c⟩ := collapseExists P (h1 Z (RealizationFiber.coCof hb) _ _ ha).2
  obtain ⟨c'⟩ := collapseExists P (h1 C (RealizationFiber.coCof ha) _ _ hb).1
  obtain ⟨cc⟩ := collapseExists P (coBox box ha hb z)
  have hp := RealizationFiber.coZero (h1 A ha.1 _ _ hb).1
  have hq := RealizationFiber.coZero (h1 X hb.1 _ _ ha).2
  let u := z.isPushout.desc b a eq
  let v := z.isPushout.desc (0 : B ⊗ X ⟶ A ⊗ Z) (A ◁ p) (by rw [comp_zero]; exact hp.symm)
  let t := z.isPushout.desc (q ▷ X) (0 : A ⊗ Y ⟶ C ⊗ X) (by rw [comp_zero]; exact hq)
  have ue : z.ι ≫ f = u ≫ k := by
    apply z.hom_ext <;> unfold u
    · rw [← Category.assoc,z.inl_ι,← Category.assoc z.inl,IsPushout.inl_desc]; exact hr
    · rw [← Category.assoc,z.inr_ι,← Category.assoc z.inr,IsPushout.inr_desc]; exact hl
  have ve : z.ι ≫ B ◁ p = v ≫ i ▷ Z := by
    apply z.hom_ext <;> unfold v
    · rw [← Category.assoc,z.inl_ι,← Category.assoc z.inl,IsPushout.inl_desc,zero_comp]
      exact RealizationFiber.coZero (h1 B by0 _ _ hb).1
    · rw [← Category.assoc,z.inr_ι,← Category.assoc z.inr,IsPushout.inr_desc]
      exact (whisker_exchange i p).symm
  have te : z.ι ≫ q ▷ Y = t ≫ C ◁ j := by
    apply z.hom_ext <;> unfold t
    · rw [← Category.assoc,z.inl_ι,← Category.assoc z.inl,IsPushout.inl_desc]
      exact whisker_exchange q j
    · rw [← Category.assoc,z.inr_ι,← Category.assoc z.inr,IsPushout.inr_desc,zero_comp]
      exact RealizationFiber.coZero (h1 Y yy _ _ ha).2
  refine ⟨c,c',?_⟩
  intro d e he
  have vu := δ_nat cc c (z := 𝟙 _) ve
    (by rw [Category.comp_id,tensorHom_def']) hs d e he
  have tu := δ_nat cc c' (z := 𝟙 _) te
    (by rw [Category.comp_id,MonoidalCategory.tensorHom_def]) hs d e he
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at vu tu
  have sum : (π e).map (u ≫ w) = (π e).map (t ≫ s) + (π e).map (v ≫ l) := by
    apply splitSum hw z.isPushout
    · unfold t u; rw [← Category.assoc,IsPushout.inl_desc,bs,← Category.assoc,IsPushout.inl_desc]
    · unfold t; rw [← Category.assoc,IsPushout.inr_desc,zero_comp]
    · unfold v; rw [← Category.assoc,IsPushout.inl_desc,zero_comp]
    · unfold v u; rw [← Category.assoc,IsPushout.inr_desc,al,← Category.assoc,IsPushout.inr_desc]
  rw [← Category.assoc,δ_nat cc o ue hg,Category.assoc,← Functor.map_comp,sum,
    Preadditive.comp_add,Functor.map_comp,Functor.map_comp,← Category.assoc,← tu,
    ← Category.assoc,← vu,add_comm]
end Faces

section TowerFaces
variable {V : Window L N} {O : Window K N}
  (pair : Strict T.toPair N U V O)

lemma leftCell (p q b a c : ℕ) (e : a = b+q) (ec : c = p+q)
    (hp : p ≤ b) (ha : a ≤ N) :
    letI := P.strict
    descend U p b hp ▷ V.A q ≫ cell pair p q c ec =
      cell pair b q a e ≫ descend O c a (by omega) := by
  subst c
  let := P.strict
  unfold cell
  erw [eqToHom_refl,Category.comp_id]
  exact leftLong pair p q b a e hp ha

lemma rightCell (p q b a c : ℕ) (e : a = p+b) (ec : c = p+q)
    (hq : q ≤ b) (ha : a ≤ N) :
    letI := P.strict
    U.A p ◁ descend V q b hq ≫ cell pair p q c ec =
      cell pair p b a e ≫ descend O c a (by omega) := by
  subst c
  let := P.strict
  unfold cell
  erw [eqToHom_refl,Category.comp_id]
  exact rightLong pair p q b a e hq ha

def layerCell (p q a : ℕ) (e : a = p+q) :
    letI := P.strict; U.B p ⊗ V.B q ⟶ O.B a :=
  letI := P.strict
  pair.g p q ≫ eqToHom (by rw [e])

lemma cell_quot (p q a : ℕ) (e : a = p+q) (ha : a < N) :
    letI := P.strict
    (U.p p ⊗ₘ V.p q) ≫ layerCell pair p q a e = cell pair p q a e ≫ O.p a := by
  subst a
  let := P.strict
  unfold cell layerCell
  erw [eqToHom_refl,Category.comp_id,eqToHom_refl,Category.comp_id,pair.quot p q ha]

lemma towerBoundary (p q r s c : ℕ) (hp : p+1 ≤ r) (hq : q+1 ≤ s)
    (e : c = r+q) (e' : c = p+s) (hn : r+s ≤ N)
    (A : Long U p r hp) (B : Long V q s hq) (C : Long O (p+q) c (by omega)) :
    letI := P.strict
    ∀ (g : A.Q ⊗ B.Q ⟶ C.Q), (A.incl ⊗ₘ B.incl) ≫ g = pair.f p q ≫ C.incl →
    ∃ (a : Collapse (descend U p r (by omega) ▷ B.Q) (A.incl ▷ B.Q))
      (b : Collapse (A.Q ◁ descend V q s (by omega)) (A.Q ◁ B.incl)),
      ∀ d j (he : d = j+1),
      (π d).map g ≫ δ C.collapse K.hs d j he ≫ (π j).map (O.p c) =
        (δ a K.hs d j he ≫ (π j).map ((U.p r ⊗ₘ B.res) ≫ layerCell pair r q c e)) +
        (δ b K.hs d j he ≫ (π j).map ((A.res ⊗ₘ V.p s) ≫ layerCell pair p s c e')) := by
  let := P.strict
  intro g hg
  refine boxBoundary P K.hs C.collapse (O.p c) A.cof B.cof (O.cofB c)
    (pair.f p q) g (cell pair r q c e) (cell pair p s c e') _ _
    (leftLong pair p q r c e (by omega) (by omega))
    (rightLong pair p q s c e' (by omega) (by omega)) hg ?_ ?_ ?_
  · exact (leftCell pair p s r (r+s) c rfl e' (by omega) hn).trans
      (rightCell pair r q s (r+s) c rfl e (by omega) hn).symm
  · erw [← id_tensorHom _ B.incl,← Category.assoc,tensorHom_comp_tensorHom,
      B.square,Category.id_comp,cell_quot pair r q c e (by omega)]
  · erw [← tensorHom_id A.incl,← Category.assoc,tensorHom_comp_tensorHom,
      A.square,Category.id_comp,cell_quot pair p s c e' (by omega)]
end TowerFaces

section Cross
variable {V : Window L N} {O : Window K N}
  {A B C : Sp.{u}}

def cross (S : SphereSystem P) (a : cofObj P A) (b : cofObj P B)
    (n l m : ℤ) (e : m = n+l) (x : (π (-n)).obj A) (y : (π (-l)).obj B) :
    (π (-m)).obj (letI := P.strict; A ⊗ B) := by
  subst m
  exact strictEval S a b (𝟙 _) n l (representStrict S _ x).choose (representStrict S _ y).choose

lemma cross_map (S : SphereSystem P) (a : cofObj P A) (b : cofObj P B)
    (n l : ℤ) (x : (π (-n)).obj A) (y : (π (-l)).obj B)
    (g : (letI := P.strict; A ⊗ B) ⟶ C) :
    (π (-(n+l))).map g (cross S a b n l _ rfl x y) =
      strictEval S a b g n l (representStrict S _ x).choose (representStrict S _ y).choose := by
  let := P.strict
  let := P.derived
  unfold cross strictEval
  dsimp only
  erw [CategoryTheory.Functor.map_id,Category.comp_id,← ConcreteCategory.comp_apply,
    ← (piIso (-(n+l))).hom.naturality,Functor.comp_map,ConcreteCategory.comp_apply,
    ← evalComp,Category.assoc]
  rfl

lemma representedProjection (S : SphereSystem P) (n : ℤ) (x : (π (-n)).obj A) (p : ℕ)
    (U : Window M N) (u : A ⟶ U.B p) :
    (homotopy (-n)).map ((representStrict S _ x).choose ≫ orthQ.map u ≫ (U.b p).hom) (S.a _) =
      ((π (-n)).map u ≫ (layerIso U p (-n)).hom) x :=
  (π_eval u (S.a _) (representStrict S _ x).choose (U.b p)).symm.trans
    (congrArg (fun z => ((π (-n)).map u ≫ (layerIso U p (-n)).hom) z)
      (representStrict S _ x).choose_spec)

lemma cross_layer (rep : Represents S T h i k μ) (pair : Strict T.toPair N U V O)
    (p q c : ℕ) (ec : c = p+q) (hc : c < N)
    (a : cofObj P A) (b : cofObj P B) (u : A ⟶ U.B p) (v : B ⟶ V.B q)
    (n l m : ℤ) (e : m = n+l) (x : (π (-n)).obj A) (y : (π (-l)).obj B) :
    letI := P.strict
    (layerIso O c (-m)).hom ((π (-m)).map ((u ⊗ₘ v) ≫ layerCell pair p q c ec)
      (cross S a b n l m e x y)) =
    μ p q n l c m (by omega) e (((π (-n)).map u ≫ (layerIso U p (-n)).hom) x)
      (((π (-l)).map v ≫ (layerIso V q (-l)).hom) y) := by
  subst c m
  let := P.strict
  let g := (u ⊗ₘ v) ≫ layerCell pair p q (p+q) rfl
  have hg : g ≫ 𝟙 _ = (u ⊗ₘ v) ≫ pair.g p q := by
    unfold g layerCell
    rw [Category.comp_id,eqToHom_refl,Category.comp_id]
  have r := strictEval_project rep pair p q hc a b g u v (𝟙 _) hg n l
    (representStrict S _ x).choose (representStrict S _ y).choose
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at r
  refine (congrArg (fun z => (layerIso O (p+q) (-(n+l))).hom z)
    (cross_map S a b n l x y g)).trans (r.trans ?_)
  exact congrArg₂ (fun x y => μ p q n l (p+q : ℕ) (n+l) (by omega) rfl x y)
    (representedProjection S n x p U u) (representedProjection S l y q V v)

/-- The one-variable comparisons with suspension that are needed on strict spectra. -/
structure TensorBoundary (S : SphereSystem P) : Prop where
  first : letI := P.strict
    ∀ {A B C Z : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C}
      (_co : letI := P.model; SmashSpec.cofiber i q) (a : cofObj P A) (c : cofObj P C)
      (z : cofObj P Z) (o : Collapse i q) (r : Collapse (i ▷ Z) (q ▷ Z))
      (hs : HS.{u}) (n l : ℤ) (x : (π (-n)).obj C) (y : (π (-l)).obj Z),
      δ r hs (-(n+l)) (-(n+l+1)) (by omega) (cross S c z n l _ rfl x y) =
        cross S a z (n+1) l (n+l+1) (by omega) (δ o hs (-n) (-(n+1)) (by omega) x) y
  second : letI := P.strict
    ∀ {A B C Z : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C}
      (_co : letI := P.model; SmashSpec.cofiber i q) (a : cofObj P A) (c : cofObj P C)
      (z : cofObj P Z) (o : Collapse i q) (r : Collapse (Z ◁ i) (Z ◁ q))
      (hs : HS.{u}) (n l : ℤ) (x : (π (-n)).obj Z) (y : (π (-l)).obj C),
      δ r hs (-(n+l)) (-(n+l+1)) (by omega) (cross S z c n l _ rfl x y) =
        sign n (cross S z a n (l+1) (n+l+1) (by omega) x (δ o hs (-l) (-(l+1)) (by omega) y))

end Cross
section Assemble
variable {V : Window L N} {O : Window K N}

lemma atTop (h : Laws M) (U : Window M N) (p : ℕ) (hp : p < N) (d : ℤ)
    (x : (π (-d)).obj (U.A p)) :
    ((π (-d)).map (U.p p) ≫ (layerIso U p (-d)).hom) x =
    j (couple M h) p d ((stageIso U p (-d)).hom x) :=
  DFunLike.congr_fun (congrArg (fun f => ConcreteCategory.hom f) (π_project U p hp (-d))) x

lemma apply_sum {A B : Ab.{u}} (f g : A ⟶ B) (x : A) : (f+g) x = f x + g x := rfl

lemma sign_map (d : ℤ) {A B : Ab.{u}} (f : A ⟶ B) (x : A) :
    f (sign d x) = sign d (f x) := by
  unfold sign
  split
  · rfl
  · exact map_neg _ _

/-- Boundary of a smashed pair of long relative classes, projected
to the adjacent quotient at the upper end of the interval. -/
lemma relativeSmash (law : TensorBoundary S) (rep : Represents S T h i k μ)
    {V : Window L N} {O : Window K N} (pair : Strict T.toPair N U V O)
    (t p q : ℕ) (n l : ℤ) (wide : (p+1+t)+(q+1+t) ≤ N) (hn : p+q+1+t < N)
    (A : Long U p (p+1+t) (by omega)) (B' : Long V q (q+1+t) (by omega))
    (C : Long O (p+q) (p+q+1+t) (by omega))
    (x : (π (-n)).obj A.Q) (y : (π (-l)).obj B'.Q) :
    let I := A.segment h (by omega) n
    let J := B'.segment i (by omega) l
    let R := C.segment k (by omega) (n+l)
    ∃ z : R.Q, R.restrict z = μ p q n l (p+q) (n+l) rfl rfl (I.restrict x) (J.restrict y) ∧
      j (couple K k) (p+q+1+t : ℕ) (n+l+1) (R.δ z) =
        μ (p+1+t : ℕ) q (n+1) l (p+q+1+t : ℕ) (n+l+1) (by omega) (by omega)
          (j (couple M h) (p+1+t : ℕ) (n+1) (I.δ x)) (J.restrict y) +
        sign n (μ p (q+1+t : ℕ) n (l+1) (p+q+1+t : ℕ) (n+l+1) (by omega) (by omega)
          (I.restrict x) (j (couple L i) (q+1+t : ℕ) (l+1) (J.δ y))) := by
  obtain ⟨g,hg,hs⟩ := longProduct pair t p q hn A B' C
  have ca : cofObj P A.Q := by
    let := P.model
    exact RealizationFiber.coCof A.cof
  have cb : cofObj P B'.Q := by
    let := P.model
    exact RealizationFiber.coCof B'.cof
  let := P.strict
  let z := cross S ca cb n l _ rfl x y
  refine ⟨(π (-(n+l))).map g z,?_,?_⟩
  · have hh := cross_layer rep pair p q (p+q) rfl (by omega) ca cb A.res B'.res n l _ rfl x y
    have hh' : g ≫ C.res = (A.res ⊗ₘ B'.res) ≫ layerCell pair p q (p+q) rfl := by
      unfold layerCell
      rw [eqToHom_refl,Category.comp_id]
      exact hs
    erw [← hh',Functor.map_comp,ConcreteCategory.comp_apply] at hh
    exact hh
  · let r := p+1+t
    let s := q+1+t
    let c := p+q+1+t
    obtain ⟨a,b,eq⟩ := towerBoundary pair p q r s c (by omega) (by omega)
      (by omega) (by omega) wide A B' C g hg
    have val := DFunLike.congr_fun (congrArg (fun f => ConcreteCategory.hom f)
      (eq (-(n+l)) (-(n+l+1)) (by omega))) z
    have lv := law.first A.cof (U.cof r) ca cb A.collapse a K.hs n l x y
    have rv := law.second B'.cof (V.cof s) cb ca B'.collapse b K.hs n l x y
    have el := cross_layer rep pair r q c (by omega) hn (U.cof r) cb (U.p r) B'.res
      (n+1) l (n+l+1) (by omega) (δ A.collapse K.hs (-n) (-(n+1)) (by omega) x) y
    have er := cross_layer rep pair p s c (by omega) hn ca (V.cof s) A.res (V.p s)
      n (l+1) (n+l+1) (by omega) x (δ B'.collapse K.hs (-l) (-(l+1)) (by omega) y)
    have el := el.trans (congrArg (fun z => μ r q (n+1) l c (n+l+1) (by omega) (by omega) z (((π (-l)).map B'.res ≫ (layerIso V q (-l)).hom) y)) (atTop h U r (by omega) (n+1) _))
    have er := er.trans (congrArg (fun z => μ p s n (l+1) c (n+l+1) (by omega) (by omega) (((π (-n)).map A.res ≫ (layerIso U p (-n)).hom) x) z) (atTop i V s (by omega) (l+1) _))
    have v := congrArg (fun w => (layerIso O c (-(n+l+1))).hom w) val
    simp only [AddCommGrpCat.comp_apply,apply_sum,map_add] at v
    unfold z at v
    erw [lv,rv,sign_map,sign_map,el,er] at v
    exact (atTop k O c hn (n+l+1) (δ C.collapse K.hs (-(n+l)) (-(n+l+1)) (by omega) ((π (-(n+l))).map g z))).symm.trans v
end Assemble

section Comparison
open Limits DerivedSmash TowerRealization.FilteredSmash
attribute [local instance] RealizationFiber.strictZeros
variable {A B C D E' F' Z : Sp.{u}} {f : A ⟶ B} {q : B ⟶ C}

lemma strictRep_nat (S : SphereSystem P) (d : ℤ) (x : (π d).obj A) (u : A ⟶ B) :
    (representStrict S d ((π d).map u x)).choose =
      (representStrict S d x).choose ≫ orthQ.map u := by
  apply (S.universal d _).1
  apply ((ConcreteCategory.isIso_iff_bijective _).mp ((piIso d).app B).isIso_hom).1
  change ((piIso d).app B).hom ((homotopy d).map _ (S.a d)) =
    ((piIso d).app B).hom ((homotopy d).map (_ ≫ orthQ.map u) (S.a d))
  erw [(representStrict S d ((π d).map u x)).choose_spec,evalComp,
    ← ConcreteCategory.comp_apply, (piIso d).hom.naturality u,ConcreteCategory.comp_apply,
    (representStrict S d x).choose_spec]

lemma cross_nat (S : SphereSystem P) (a : cofObj P A) (b : cofObj P B)
    (c : cofObj P C) (z : cofObj P Z) (u : A ⟶ C) (v : B ⟶ Z)
    (n l : ℤ) (x : (π (-n)).obj A) (y : (π (-l)).obj B) :
    letI := P.strict
    (π (-(n+l))).map (u ⊗ₘ v) (cross S a b n l _ rfl x y) =
      cross S c z n l _ rfl ((π (-n)).map u x) ((π (-l)).map v y) := by
  let := P.strict
  let := P.derived
  rw [cross_map]
  unfold cross strictEval
  dsimp only
  erw [strictRep_nat S _ x u,strictRep_nat S _ y v,CategoryTheory.Functor.map_id,
    Category.comp_id,← tensorHom_comp_tensorHom,Category.assoc,tensorNat P a b c z]
  rfl

lemma π_initial (P : Presentation.{u}) :
    letI := P.model
    ∀ d (x : (π d).obj (⊥_ Sp.{u})), x = 0 := by
  let := P.model
  let O := ⊥_ Sp.{u}
  have hi : IsCofibrant O :=
    (isCofibrant_iff_of_isInitial (𝟙 _) initialIsInitial).mpr (by infer_instance)
  have h : SmashSpec.cofiber (𝟙 O) (𝟙 O) :=
    ⟨hi,by infer_instance,O,initialIsInitial,𝟙 _,𝟙 _,IsPushout.id_vert _⟩
  obtain ⟨c⟩ := collapseExists P h
  intro d x
  have e := π_exact c d
  rw [CategoryTheory.Functor.map_id] at e
  exact (e x).mpr ⟨x,rfl⟩

def NullMiddle (B : Sp.{u}) : Prop := ∀ d (x : (π d).obj B), x = 0

lemma null_of_weak (P : Presentation.{u}) (B : Sp.{u}) :
    letI := P.model
    WeakEquivalence (initial.to B) → NullMiddle B := by
  let := P.model
  intro h d x
  have he := (weakEquivalence_iff _).mp h
  rw [P.weak_eq] at he
  have : IsIso ((π d).map (initial.to B)) := he d
  obtain ⟨y,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp this).2 x
  rw [π_initial P d y,map_zero]

lemma δ_bijective (o : Collapse f q) (hb : NullMiddle B) (hs : HS.{u})
    (d e : ℤ) (h : d = e+1) :
    Function.Bijective (δ o hs d e h) := by
  obtain ⟨hl,hr⟩ := δ_exact o hs d e h
  constructor
  · intro x y eq
    obtain ⟨z,hz⟩ := (hl (x-y)).mp (by rw [map_sub,eq,sub_self])
    rw [hb d z,map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · intro x
    exact (hr x).mp (hb e _)

structure ConeOver (P : Presentation.{u}) (A : Sp.{u}) where
  B : Sp.{u}
  Q : Sp.{u}
  i : A ⟶ B
  p : B ⟶ Q
  cof : letI := P.model; SmashSpec.cofiber i p
  null : NullMiddle B
  o : Collapse i p

structure Under (P : Presentation.{u}) {A B C : Sp.{u}} (f : A ⟶ B) (q : B ⟶ C)
    (R : ConeOver P A) where
  v : B ⟶ R.B
  u : C ⟶ R.Q
  left : f ≫ v = R.i
  right : q ≫ u = v ≫ R.p

/-- A factorization of the zero map gives a contractible cone admitting
strict comparison maps from all cofibrations with the given source. -/
lemma commonCone (P : Presentation.{u}) (A : Sp.{u}) (a : cofObj P A) :
    ∃ R : ConeOver P A, ∀ {B C : Sp.{u}} {f : A ⟶ B} {q : B ⟶ C},
      (letI := P.model; SmashSpec.cofiber f q) → Nonempty (Under P f q R) := by
  let := P.model
  let d := MorphismProperty.factorizationData (cofibrations Sp.{u}) (trivialFibrations Sp.{u})
    (0 : A ⟶ ⊥_ Sp.{u})
  obtain ⟨U,r,hr⟩ := RealizationFiber.coExists d.i a ((cofibration_iff _).mpr d.hi)
  have := (weakEquivalence_iff _).mpr d.hp.2
  have := (fibration_iff _).mpr d.hp.1
  have w : WeakEquivalence (initial.to d.Z) :=
    weakEquivalence_of_postcomp_of_fac (initialIsInitial.hom_ext (initial.to d.Z ≫ d.p) (𝟙 _))
  obtain ⟨o⟩ := collapseExists P hr
  refine ⟨⟨d.Z,U,d.i,r,hr,null_of_weak P _ w,o⟩,?_⟩
  intro B C f q hf
  have := hf.2.1
  have h : CommSq d.i f d.p 0 := ⟨by rw [d.fac,comp_zero]⟩
  obtain ⟨u,hu⟩ := RealizationFiber.coDesc hf (h.lift ≫ r) (by
    rw [← Category.assoc,h.fac_left,RealizationFiber.coZero hr])
  exact ⟨⟨h.lift,u,h.fac_left,hu⟩⟩

lemma Under.boundary {R : ConeOver P A} (t : Under P f q R) (o : Collapse f q)
    (hs : HS.{u}) (d e : ℤ) (he : d = e+1) :
    (π d).map t.u ≫ δ R.o hs d e he = δ o hs d e he := by
  have h := δ_nat o R.o (x := 𝟙 A) (t.left.trans (Category.id_comp _).symm) t.right hs d e he
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at h
  exact h

lemma coneTensors (R : ConeOver P A) (z : cofObj P Z) :
    letI := P.strict
    Nonempty (Collapse (R.i ▷ Z) (R.p ▷ Z)) ∧ Nonempty (Collapse (Z ◁ R.i) (Z ◁ R.p)) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  have t := (DerivedSmash.exactness box).1 Z z _ _ R.cof
  exact ⟨collapseExists P t.2,collapseExists P t.1⟩

lemma ConeOver.cofQ (R : ConeOver P A) : cofObj P R.Q := by
  let := P.model
  exact RealizationFiber.coCof R.cof

lemma Under.first {R : ConeOver P A} (t : Under P f q R) (S : SphereSystem P)
    (c : cofObj P C) (z : cofObj P Z) :
    letI := P.strict
    ∀ (r : Collapse (f ▷ Z) (q ▷ Z)) (s : Collapse (R.i ▷ Z) (R.p ▷ Z))
      (hs : HS.{u}) (n l : ℤ) (x : (π (-n)).obj C) (y : (π (-l)).obj Z),
      δ r hs (-(n+l)) (-(n+l+1)) (by omega) (cross S c z n l _ rfl x y) =
      δ s hs (-(n+l)) (-(n+l+1)) (by omega)
        (cross S R.cofQ z n l _ rfl ((π (-n)).map t.u x) y) := by
  let := P.strict
  intro r s hs n l x y
  have h := δ_nat r s (x := 𝟙 _) (y := t.v ▷ Z) (z := t.u ▷ Z)
    (by rw [← comp_whiskerRight,t.left,Category.id_comp])
    (by rw [← comp_whiskerRight,t.right,comp_whiskerRight])
    hs (-(n+l)) (-(n+l+1)) (by omega)
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at h
  have e := cross_nat S c z R.cofQ z t.u (𝟙 _) n l x y
  rw [tensorHom_id,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at e
  rw [← h,ConcreteCategory.comp_apply,e]

lemma Under.second {R : ConeOver P A} (t : Under P f q R) (S : SphereSystem P)
    (c : cofObj P C) (z : cofObj P Z) :
    letI := P.strict
    ∀ (r : Collapse (Z ◁ f) (Z ◁ q)) (s : Collapse (Z ◁ R.i) (Z ◁ R.p))
      (hs : HS.{u}) (n l : ℤ) (x : (π (-n)).obj Z) (y : (π (-l)).obj C),
      δ r hs (-(n+l)) (-(n+l+1)) (by omega) (cross S z c n l _ rfl x y) =
      δ s hs (-(n+l)) (-(n+l+1)) (by omega)
        (cross S z R.cofQ n l _ rfl x ((π (-l)).map t.u y)) := by
  let := P.strict
  intro r s hs n l x y
  have h := δ_nat r s (x := 𝟙 _) (y := Z ◁ t.v) (z := Z ◁ t.u)
    (by rw [← MonoidalCategory.whiskerLeft_comp,t.left,Category.id_comp])
    (by rw [← MonoidalCategory.whiskerLeft_comp,t.right,MonoidalCategory.whiskerLeft_comp])
    hs (-(n+l)) (-(n+l+1)) (by omega)
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at h
  have e := cross_nat S z c z R.cofQ (𝟙 _) t.u n l x y
  rw [id_tensorHom,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at e
  rw [← h,ConcreteCategory.comp_apply,e]

/-- It suffices to test the two suspension formulas on one cone per
cofibrant object. There is no extension hypothesis on the chosen cone. -/
structure SuspensionTest (S : SphereSystem P) (R : ConeOver P A) : Prop where
  first : letI := P.strict
    ∀ {Z : Sp.{u}} (z : cofObj P Z) (r : Collapse (R.i ▷ Z) (R.p ▷ Z))
      (hs : HS.{u}) (n l : ℤ) (x : (π (-n)).obj R.Q) (y : (π (-l)).obj Z),
      δ r hs (-(n+l)) (-(n+l+1)) (by omega) (cross S R.cofQ z n l _ rfl x y) =
        cross S R.cof.1 z (n+1) l (n+l+1) (by omega) (δ R.o hs (-n) (-(n+1)) (by omega) x) y
  second : letI := P.strict
    ∀ {Z : Sp.{u}} (z : cofObj P Z) (r : Collapse (Z ◁ R.i) (Z ◁ R.p))
      (hs : HS.{u}) (n l : ℤ) (x : (π (-n)).obj Z) (y : (π (-l)).obj R.Q),
      δ r hs (-(n+l)) (-(n+l+1)) (by omega) (cross S z R.cofQ n l _ rfl x y) =
        sign n (cross S z R.cof.1 n (l+1) (n+l+1) (by omega) x
          (δ R.o hs (-l) (-(l+1)) (by omega) y))

lemma compareConeClasses (a : cofObj P A) (h : letI := P.model; SmashSpec.cofiber f q)
    (o : Collapse f q) (R : ConeOver P A) (hs : HS.{u}) (d e : ℤ) (he : d = e+1)
    (x : (π d).obj C) :
    ∃ (W : ConeOver P A) (t : Under P f q W) (s : Under P R.i R.p W) (y : (π d).obj R.Q),
      (π d).map t.u x = (π d).map s.u y ∧ δ R.o hs d e he y = δ o hs d e he x := by
  obtain ⟨W,hw⟩ := commonCone P A a
  obtain ⟨t⟩ := hw h
  obtain ⟨s⟩ := hw R.cof
  obtain ⟨y,hy⟩ := (δ_bijective R.o R.null hs d e he).2 (δ o hs d e he x)
  refine ⟨W,t,s,y,?_,hy⟩
  apply (δ_bijective W.o W.null hs d e he).1
  rw [← ConcreteCategory.comp_apply,t.boundary o,← ConcreteCategory.comp_apply,
    s.boundary R.o,hy]

lemma ofSuspensionTests (S : SphereSystem P)
    (test : ∀ (A : Sp.{u}), cofObj P A → ∃ R : ConeOver P A, SuspensionTest S R) :
    TensorBoundary S := by
  let := P.strict
  constructor
  · intro A B C Z i q h a c z o r hs n l x y
    obtain ⟨R,hr⟩ := test A a
    obtain ⟨W,t,s,v,hv,he⟩ := compareConeClasses a h o R hs (-n) (-(n+1)) (by omega) x
    obtain ⟨w⟩ := (coneTensors W z).1
    obtain ⟨u⟩ := (coneTensors R z).1
    rw [t.first S c z r w,hv,← s.first S R.cofQ z u w,hr.first z u,he]
  · intro A B C Z i q h a c z o r hs n l x y
    obtain ⟨R,hr⟩ := test A a
    obtain ⟨W,t,s,v,hv,he⟩ := compareConeClasses a h o R hs (-l) (-(l+1)) (by omega) y
    obtain ⟨w⟩ := (coneTensors W z).2
    obtain ⟨u⟩ := (coneTensors R z).2
    rw [t.second S c z r w,hv,← s.second S R.cofQ z u w,hr.second z u,he]
end Comparison
section UnitCone
set_option backward.isDefEq.respectTransparency false
open Limits DerivedSmash TowerRealization.FilteredSmash TowerSpheres
attribute [local instance] RealizationFiber.strictZeros

lemma coneSphere (S : SphereSystem P) (R : ConeOver P (strictZero P)) :
    Nonempty (orthQ.obj R.Q ≅ S.S 1) := by
  let := P.derived
  let U := restriction.obj (strictZero P)
  let b := convenientBoundary (restriction.map R.i)
  have hb : stableEquivalences b := by
    intro d
    obtain ⟨e,rfl⟩ : ∃ e : ℤ, d = e+1 := ⟨d-1,by omega⟩
    let h := S.cal.hs
    let a := h.choose U.obj e
    let c := coneIso R.o (e+1)
    have hd : IsIso (δ R.o h (e+1) e rfl) := (ConcreteCategory.isIso_iff_bijective _).mpr
      (δ_bijective R.o R.null h (e+1) e rfl)
    have eq : (stableGroupFunctor (e+1)).map b =
        c.hom ≫ δ R.o h (e+1) e rfl ≫ a.hom := by
      change _ = c.hom ≫ (c.inv ≫ (stableGroupFunctor (e+1)).map b ≫ a.inv) ≫ a.hom
      erw [Category.assoc,Category.assoc,c.hom_inv_id_assoc,a.inv_hom_id,Category.comp_id]
    change IsIso ((stableGroupFunctor (e+1)).map b)
    rw [eq]
    infer_instance
  have := seqInverts P hb
  have := seqInverts P (f := R.o.c) R.o.iso
  exact ⟨(restrictIso P).app R.Q ≪≫ (asIso ((seq P).map R.o.c)).symm ≪≫
    asIso ((seq P).map b) ≪≫ (S.cal.compare.app U).symm ≪≫
    (tensorLeft (S.S 1)).mapIso (((restrictIso P).app (strictZero P)).symm ≪≫
      (unitDescent P).symm) ≪≫ ρ_ _⟩

structure UnitCone (P : Presentation.{u}) extends ConeOver P (strictZero P) where
  acyclic : letI := P.model; WeakEquivalence (initial.to B)

lemma unitConeExists (P : Presentation.{u}) : Nonempty (UnitCone P) := by
  let := P.model
  let := P.strict
  have a : IsCofibrant (strictZero P) := P.closedCof.prop_unit
  let d := MorphismProperty.factorizationData (cofibrations Sp.{u}) (trivialFibrations Sp.{u})
    (0 : strictZero P ⟶ ⊥_ Sp.{u})
  obtain ⟨Q,r,hr⟩ := RealizationFiber.coExists d.i a ((cofibration_iff _).mpr d.hi)
  have := (weakEquivalence_iff _).mpr d.hp.2
  have w : WeakEquivalence (initial.to d.Z) :=
    weakEquivalence_of_postcomp_of_fac (initialIsInitial.hom_ext (initial.to d.Z ≫ d.p) (𝟙 _))
  obtain ⟨o⟩ := collapseExists P hr
  exact ⟨⟨⟨d.Z,Q,d.i,r,hr,null_of_weak P _ w,o⟩,w⟩⟩

variable (R : UnitCone P) {A A' : Sp.{u}} (a : cofObj P A)

def coneIn (R : UnitCone P) (A : Sp.{u}) :
    letI := P.strict; A ⟶ R.B ⊗ A :=
  letI := P.strict
  (λ_ A).inv ≫ R.i ▷ A

lemma tensorCo :
    letI := P.strict
    letI := P.model
    cofObj P A → SmashSpec.cofiber (coneIn R A) (R.p ▷ A) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  intro ha
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  obtain ⟨_,hi,O,z,u,v,t⟩ := ((DerivedSmash.exactness box).1 A ha _ _ R.cof).2
  have : Cofibration (R.i ▷ A) := hi
  refine ⟨ha,?_,O,z,(λ_ A).inv ≫ u,v,?_⟩
  · unfold coneIn; infer_instance
  · simpa only [coneIn,Category.id_comp] using (IsPushout.of_horiz_isIso (show CommSq (λ_ A).inv ((λ_ A).inv ≫ u) u (𝟙 O)
      from ⟨by rw [Category.comp_id]⟩)).paste_horiz t

lemma tensorNull : cofObj P A → NullMiddle (letI := P.strict; R.B ⊗ A) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  intro ha
  have box : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  have hc := R.cof.2.1
  have : IsCofibrant R.B := isCofibrant_of_cofibration R.i (hX := R.cof.1)
  have h := (rightTensor box A ha (initial.to R.B) inferInstance).2 R.acyclic
  let u := IsInitial.isInitialObj (tensorRight A) _ initialIsInitial
  have := isIso_of_isInitial initialIsInitial u (initial.to _)
  apply null_of_weak P
  erw [initialIsInitial.hom_ext (initial.to _) (initial.to _ ≫ (tensorRight A).map (initial.to R.B))]
  infer_instance

def suspended (R : UnitCone P) {A : Sp.{u}} (a : cofObj P A) : ConeOver P A :=
  letI := P.strict
  ⟨R.B ⊗ A,R.Q ⊗ A,coneIn R A,R.p ▷ A,tensorCo R a,tensorNull R a,
    (collapseExists P (tensorCo R a)).some⟩
end UnitCone

section Normalize
open TowerRealization.FilteredSmash TowerSpheres Functor
variable (R : UnitCone P) {A B : Sp.{u}} {T : Ho.{u}}
  (t : orthQ.obj R.Q ≅ T) (a : cofObj P A) (b : cofObj P B)

def unitComparison (a : cofObj P A) (d : ℤ) :
    (π d).obj (suspended R a).Q ≅ group (smash P T (orthQ.obj A)) d :=
  ((piIso d).app _).symm ≪≫ (homotopy d).mapIso
    (productIso P R.toConeOver.cofQ a t (Iso.refl _))

lemma unitComparison_nat (d : ℤ) (f : A ⟶ B) :
    letI := P.strict
    letI := P.derived
    (π d).map (R.Q ◁ f) ≫ (unitComparison R t b d).hom =
      (unitComparison R t a d).hom ≫ (homotopy d).map (T ◁ orthQ.map f) := by
  let := P.strict
  let := P.derived
  have e := productNat P R.toConeOver.cofQ a R.toConeOver.cofQ b
    (a := t) (b := Iso.refl _) (c := t) (d := Iso.refl _)
    (f := 𝟙 _) (g := f) (i := 𝟙 _) (j := orthQ.map f)
    (by rw [CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id])
    (by simp)
  rw [id_tensorHom,id_tensorHom] at e
  simp only [unitComparison,Iso.trans_hom,Iso.symm_hom]
  erw [← Category.assoc,(piIso d).inv.naturality (R.Q ◁ f),Functor.comp_map,Category.assoc,
    ← Functor.map_comp,e,Functor.map_comp,Category.assoc]
  rfl

lemma suspension_nat (hs : HS.{u}) (d : ℤ) (f : A ⟶ B) :
    letI := P.strict
    (π (d+1)).map (R.Q ◁ f) ≫ δ (suspended R b).o hs (d+1) d rfl =
      δ (suspended R a).o hs (d+1) d rfl ≫ (π d).map f := by
  let := P.strict
  apply δ_nat (y := R.B ◁ f)
  · change coneIn R A ≫ R.B ◁ f = f ≫ coneIn R B
    unfold coneIn
    erw [Category.assoc,← whisker_exchange,← Category.assoc,
      ← leftUnitor_inv_naturality,Category.assoc]
  · exact (whisker_exchange R.p f).symm

def unitDesuspend (a : cofObj P A) (hs : HS.{u}) (d : ℤ) :
    group (smash P T (orthQ.obj A)) (d+1) ≅ group (orthQ.obj A) d :=
  letI : IsIso (δ (suspended R a).o hs (d+1) d rfl) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (δ_bijective _ (suspended R a).null _ _ _ _)
  (unitComparison R t a (d+1)).symm ≪≫ asIso (δ (suspended R a).o hs (d+1) d rfl) ≪≫
    ((piIso d).app A).symm

lemma unitDesuspend_nat (hs : HS.{u}) (d : ℤ) (f : A ⟶ B) :
    letI := P.derived
    (homotopy (d+1)).map (T ◁ orthQ.map f) ≫ (unitDesuspend R t b hs d).hom =
      (unitDesuspend R t a hs d).hom ≫ (homotopy d).map (orthQ.map f) := by
  let := P.strict
  let := P.derived
  apply (cancel_epi (unitComparison R t a (d+1)).hom).mp
  simp only [unitDesuspend,Iso.trans_hom,Iso.symm_hom,asIso_hom]
  erw [← Category.assoc,← unitComparison_nat R t a b _ f,Category.assoc,
    Iso.hom_inv_id_assoc,← Category.assoc,suspension_nat R a b hs d f,Category.assoc,
    Category.assoc (unitComparison R t a (d+1)).inv,Iso.hom_inv_id_assoc,Category.assoc (δ (suspended R a).o hs (d+1) d rfl),
    (piIso d).inv.naturality f]
  rfl

/-- Descend the inverse boundary of the unit cone smashed with a
cofibrant object to a natural suspension isomorphism on the localization. -/
lemma unitShift (hs : HS.{u}) (d : ℤ) :
    letI := P.derived
    ∃ σ : homotopy d ≅ tensorLeft T ⋙ homotopy (d+1),
      ∀ {A : Sp.{u}} (a : cofObj P A),
        σ.inv.app (orthQ.obj A) = (unitDesuspend R t a hs d).hom := by
  let := P.model
  let := P.derived
  have : orthQ.{u}.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  let L := CofibrantObject.ι ⋙ orthQ.{u}
  let W := weakEquivalences (CofibrantObject Sp.{u})
  let G := tensorLeft T ⋙ homotopy (d+1)
  let β : L ⋙ G ≅ L ⋙ homotopy d :=
    NatIso.ofComponents (fun A => unitDesuspend R t A.property hs d)
      (fun f => unitDesuspend_nat R t _ _ hs d f.hom)
  refine ⟨(Localization.liftNatIso L W (L ⋙ G) (L ⋙ homotopy d) G (homotopy d) β).symm,?_⟩
  intro A ha
  change (Localization.liftNatIso L W (L ⋙ G) (L ⋙ homotopy d) G (homotopy d) β).hom.app
    (L.obj ⟨A,ha⟩) = _
  rw [Localization.liftNatIso_hom,Localization.liftNatTrans_app]
  change (𝟙 _ ≫ (unitDesuspend R t ha hs d).hom ≫ 𝟙 _) = _
  rw [Category.id_comp,Category.comp_id]
end Normalize
section Orient
open Functor

def conjugateShift {C : Type*} [Category* C] {A B : C} (s t : A ≅ B) :
    (A ≅ A) ≃ (B ≅ B) where
  toFun x := s.symm ≪≫ x ≪≫ t
  invFun y := s ≪≫ y ≪≫ t.symm
  left_inv x := by ext; simp
  right_inv y := by ext; simp

lemma adjust (S : SphereSystem P) :
    letI := P.derived
    ∀ σ : ∀ d, homotopy d ≅ tensorLeft (S.S 1) ⋙ homotopy (d+1),
      ∃ θ : ∀ d, homotopy d ≅ homotopy d, ∀ d X,
        (θ d).hom.app X ≫ (σ d).hom.app X =
          (S.cal.shift d).hom.app X ≫ (θ (d+1)).hom.app (S.S 1 ⊗ X) := by
  let := P.derived
  intro σ
  let := TowerSpheres.tensorEquivalence S.cal
  let E := (tensorLeft (S.S 1)).asEquivalence
  let G := (E.congrLeft (E := Ab.{u})).fullyFaithfulInverse
  let w (i : ℤ) := G.isoEquiv (X := homotopy i) (Y := homotopy i)
  obtain ⟨θ,_,h⟩ := TowerSpheres.propagate (X := fun i => homotopy i ≅ homotopy i)
    (fun i => (conjugateShift (S.cal.shift i) (σ i)).trans (w (i+1)).symm) (Iso.refl _)
  refine ⟨θ,?_⟩
  intro d X
  have u : w (d+1) (θ (d+1)) = (S.cal.shift d).symm ≪≫ θ d ≪≫ σ d := by
    rw [h d]
    exact (w _).apply_symm_apply _
  have e := congrArg (fun i => i.hom.app X) u
  change (θ (d+1)).hom.app (S.S 1 ⊗ X) =
    (S.cal.shift d).inv.app X ≫ (θ d).hom.app X ≫ (σ d).hom.app X at e
  rw [e,Iso.hom_inv_id_app_assoc]

lemma autUniversal {A : Ho.{u}} {d : ℤ} {x : group A d} (h : Universal A d x)
    (θ : homotopy d ≅ homotopy d) : Universal A d (θ.hom.app A x) := by
  intro Y
  have e : (fun f : A ⟶ Y => (homotopy d).map f (θ.hom.app A x)) =
      θ.hom.app Y ∘ (fun f : A ⟶ Y => (homotopy d).map f x) := by
    funext f
    exact ConcreteCategory.congr_hom (θ.hom.naturality f).symm x
  rw [e]
  exact ((ConcreteCategory.isIso_iff_bijective _).mp (θ.app Y).isIso_hom).comp (h Y)

/-- Change the universal classes and the sequential comparison together.
The sphere objects, splitting maps and braiding remain fixed. -/
lemma reorient (S : SphereSystem P) :
    letI := P.derived
    ∀ σ : ∀ d, homotopy d ≅ tensorLeft (S.S 1) ⋙ homotopy (d+1),
      ∃ (R : SphereSystem P) (t : R.S 1 ≅ S.S 1), ∀ d X,
        (R.cal.shift d).hom.app X ≫ (homotopy (d+1)).map (t.hom ▷ X) =
          (σ d).hom.app X := by
  let := P.derived
  let := P.braiding
  intro σ
  obtain ⟨θ,h⟩ := adjust S σ
  let K : Calibration P (S.S 1) := {
    hs := S.cal.hs
    e := fun d => isoWhiskerLeft (seq P) (θ d).symm ≪≫ S.cal.e d
    compare := S.cal.compare
    shift := σ
    normalized := by
      intro U d
      apply (cancel_epi ((θ d).hom.app ((seq P).obj U))).mp
      simp only [Iso.trans_hom,NatTrans.comp_app,isoWhiskerLeft_hom,whiskerLeft_app,
        Iso.symm_hom]
      erw [← Category.assoc,h,Category.assoc,← Category.assoc ((θ (d+1)).hom.app _),
        ← (θ (d+1)).hom.naturality,Category.assoc,Iso.hom_inv_id_app_assoc,
        Category.assoc ((θ d).inv.app _),Iso.hom_inv_id_app_assoc,S.cal.normalized]
  }
  have norm (d : ℤ) : (σ d).hom.app (S.S d) ((θ d).hom.app (S.S d) (S.a d)) =
      (θ (d+1)).hom.app (S.S 1 ⊗ S.S d) ((S.cal.shift d).hom.app (S.S d) (S.a d)) :=
    ConcreteCategory.congr_hom (h d _) _
  let a (d : ℤ) := (θ d).hom.app (S.S d) (S.a d)
  have sus (d : ℤ) : (K.shift d).hom.app (S.S d) (a d) =
      (homotopy (d+1)).map (S.split 1 d (d+1) (by omega)).hom (a (d+1)) := by
    refine (norm d).trans ?_
    rw [S.suspend]
    exact ConcreteCategory.congr_hom ((θ (d+1)).hom.naturality _) _
  have swap (d : ℤ) : (homotopy (d+1)).map (β_ (S.S 1) (S.S d)).hom
      ((K.shift d).hom.app (S.S d) (a d)) =
      sign d ((homotopy (d+1)).map (S.split d 1 (d+1) rfl).hom (a (d+1))) := by
    unfold a
    erw [norm,← ConcreteCategory.comp_apply,← (θ (d+1)).hom.naturality,
      ConcreteCategory.comp_apply,S.interchange,sign_map,← ConcreteCategory.comp_apply,
      (θ (d+1)).hom.naturality,ConcreteCategory.comp_apply]
  let R : SphereSystem P := ⟨S.S,a,fun d => autUniversal (S.universal d) (θ d),
    S.zero,S.split,fun i j k h => TowerSpheres.transport (autUniversal (S.universal k) (θ k))
      (S.split i j k h),S.leftUnit,S.rightUnit,S.assoc,K,sus,swap⟩
  refine ⟨R,Iso.refl _,?_⟩
  intro d X
  erw [Iso.refl_hom,id_whiskerRight,CategoryTheory.Functor.map_id,Category.comp_id]
end Orient

section Align
open TowerSpheres TowerRealization.FilteredSmash
variable (R : UnitCone P)

structure Aligned (R : UnitCone P) (S : SphereSystem P) where
  t : orthQ.obj R.Q ≅ S.S 1
  shift : ∀ {A : Sp.{u}} (a : cofObj P A) (d : ℤ),
    (S.cal.shift d).hom.app (orthQ.obj A) =
      (unitDesuspend R t a S.cal.hs d).inv

lemma alignedSystems (S : SphereSystem P) :
    ∃ S' : SphereSystem P, Nonempty (Aligned R S') := by
  let := P.derived
  obtain ⟨t⟩ := coneSphere S R.toConeOver
  choose σ h using unitShift R t S.cal.hs
  obtain ⟨S',u,e⟩ := reorient S σ
  refine ⟨S',⟨t ≪≫ u.symm,?_⟩⟩
  intro A a d
  have eq : (unitComparison R (t ≪≫ u.symm) a (d+1)).hom ≫
      (homotopy (d+1)).map (u.hom ▷ orthQ.obj A) =
      (unitComparison R t a (d+1)).hom := by
    let v := tensorComparison P R.toConeOver.cofQ a
    change (((piIso (d+1)).app _).inv ≫ (homotopy (d+1)).map
      (v.inv ≫ ((t.hom ≫ u.inv) ⊗ₘ 𝟙 (orthQ.obj A)))) ≫ _ =
      ((piIso (d+1)).app _).inv ≫ (homotopy (d+1)).map (v.inv ≫ (t.hom ⊗ₘ 𝟙 (orthQ.obj A)))
    erw [Category.assoc,← Functor.map_comp,Category.assoc,tensorHom_id,
      ← comp_whiskerRight,Category.assoc,Iso.inv_hom_id,Category.comp_id,tensorHom_id]
  apply (cancel_mono ((homotopy (d+1)).map (u.hom ▷ orthQ.obj A))).mp
  erw [e]
  have hh : S'.cal.hs = S.cal.hs := Subsingleton.elim _ _
  have hu := h d a
  apply (cancel_mono ((σ d).inv.app (orthQ.obj A))).mp
  rw [Iso.hom_inv_id_app,hu]
  unfold unitDesuspend
  simp only [Iso.trans_inv,Iso.trans_hom,Iso.symm_inv,Iso.symm_hom]
  erw [Category.assoc,Category.assoc,← Category.assoc _ ((homotopy (d+1)).map _),
    eq,Category.assoc,Iso.hom_inv_id_assoc,hh,Iso.inv_hom_id_assoc,Iso.hom_inv_id]
end Align

section Coherence
open Functor LaxMonoidal
variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  (L : C ⥤ D) [L.LaxBraided] {A B G : C} {X Y Z : D}

def swapIn (A B G : C) : A ⊗ B ⊗ G ⟶ B ⊗ A ⊗ G :=
  (α_ A B G).inv ≫ (β_ A B).hom ▷ G ≫ (α_ B A G).hom

lemma swapIn_nat {A' B' G' : C} (f : A ⟶ A') (g : B ⟶ B') (h : G ⟶ G') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ swapIn A' B' G' = swapIn A B G ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
  unfold swapIn
  apply (cancel_epi (α_ _ _ _).hom).mp
  rw [← associator_naturality_assoc,Iso.hom_inv_id_assoc,Category.assoc (α_ _ _ _).inv,Iso.hom_inv_id_assoc,Category.assoc (_ ▷ _),
    ← associator_naturality,← Category.assoc,← Category.assoc,← tensorHom_id,← tensorHom_id,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,BraidedCategory.braiding_naturality,
    Category.id_comp,Category.comp_id]

lemma swapIn_unit (A B : C) :
    A ◁ (λ_ B).inv ≫ swapIn A (𝟙_ C) B = (λ_ (A ⊗ B)).inv := by
  unfold swapIn
  rw [braiding_tensorUnit_right,comp_whiskerRight]
  monoidal

def pack {A B : C} {X Y : D} (f : X ⟶ L.obj A) (g : Y ⟶ L.obj B) :=
  (f ⊗ₘ g) ≫ Functor.LaxMonoidal.μ L A B

lemma pack_assoc (f : X ⟶ L.obj A) (g : Y ⟶ L.obj B) (h : Z ⟶ L.obj G) :
    pack L (pack L f g) h ≫ L.map (α_ A B G).hom =
      (α_ X Y Z).hom ≫ pack L f (pack L g h) := by
  unfold pack
  rw [← Category.comp_id h,← tensorHom_comp_tensorHom,Category.assoc,Category.assoc,
    tensorHom_id,LaxMonoidal.associativity,Category.comp_id,associator_naturality_assoc]
  rw [← Category.comp_id f,← tensorHom_comp_tensorHom,Category.comp_id,id_tensorHom,Category.assoc]

lemma pack_swap (f : X ⟶ L.obj A) (g : Y ⟶ L.obj B) (h : Z ⟶ L.obj G) :
    pack L f (pack L g h) ≫ L.map (swapIn A B G) =
      swapIn X Y Z ≫ pack L g (pack L f h) := by
  have e : pack L f g ≫ L.map (β_ A B).hom = (β_ X Y).hom ≫ pack L g f := by
    unfold pack
    rw [Category.assoc,Functor.LaxBraided.braided,BraidedCategory.braiding_naturality_assoc]
  unfold swapIn
  rw [Functor.map_comp,Functor.map_comp]
  apply (cancel_epi (α_ X Y Z).hom).mp
  rw [← Category.assoc,← pack_assoc,Category.assoc,← Functor.map_comp_assoc,
      Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp,Category.assoc (α_ _ _ _).inv,Iso.hom_inv_id_assoc,Category.assoc (_ ▷ _),
      ← pack_assoc,← Category.assoc,← Category.assoc]
  congr 1
  change ((pack L f g ⊗ₘ h) ≫ Functor.LaxMonoidal.μ L _ _) ≫ _ = _ ≫ (pack L g f ⊗ₘ h) ≫ _
  rw [Category.assoc,← μ_natural_left,← Category.assoc,← tensorHom_id,
    tensorHom_comp_tensorHom,e,Category.comp_id,← Category.assoc,← tensorHom_id,
    tensorHom_comp_tensorHom,Category.id_comp]
end Coherence
section Split
open TowerRealization.FilteredSmash
variable (S : SphereSystem P)

lemma assocSplit (i j k m t d : ℤ) (hm : m = i+j) (ht : t = j+k)
    (hd : d = i+j+k) :
    letI := P.derived
    (S.split m k d (by omega)).hom ≫ (S.split i j m hm).hom ▷ S.S k ≫
        (α_ (S.S i) (S.S j) (S.S k)).hom =
    (S.split i t d (by omega)).hom ≫ S.S i ◁ (S.split j k t ht).hom := by
  subst m t d
  exact S.assoc i j k

lemma swapOne (i j : ℤ) (e : j = 1+i) :
    letI := P.derived
    letI := P.braiding
    (homotopy j).map ((S.split i 1 j (by omega)).hom ≫ (β_ (S.S i) (S.S 1)).hom) (S.a j) =
      sign i ((homotopy j).map (S.split 1 i j e).hom (S.a j)) := by
  let := P.derived
  let := P.braiding
  have ej : j = i+1 := by omega
  subst ej
  have h := S.interchange i
  rw [S.suspend] at h
  have u := congrArg (fun x => (homotopy (i+1)).map (β_ (S.S i) (S.S 1)).hom x) h
  erw [← evalComp,SymmetricCategory.symmetry,CategoryTheory.Functor.map_id,
    ConcreteCategory.id_apply,sign_map,← evalComp] at u
  rw [u]
  unfold sign
  split <;> simp

/-- Apply interchange to the first two spheres. Bilinear evaluation
transports its sign across the remaining smash factor. -/
lemma swapSplit (sm : smashPairings.{u}) (i j m t d : ℤ) (hm : m = 1+j)
    (ht : t = i+j) (hd : d = i+(1+j)) :
    letI := P.derived
    letI := P.braiding
    (homotopy d).map ((S.split i m d (by omega)).hom ≫ S.S i ◁ (S.split 1 j m hm).hom ≫
        swapIn (S.S i) (S.S 1) (S.S j)) (S.a d) =
    sign i ((homotopy d).map
      ((S.split 1 t d (by omega)).hom ≫ S.S 1 ◁ (S.split i j t ht).hom) (S.a d)) := by
  let := P.derived
  let := P.braiding
  let a := i+1
  let f := (S.split i 1 a rfl).hom ≫ (β_ (S.S i) (S.S 1)).hom
  let g := (S.split 1 i a (by omega)).hom
  let v := (α_ (S.S 1) (S.S i) (S.S j)).hom
  let w := (homotopy d).map (S.split a j d (by omega)).hom (S.a d)
  obtain ⟨b,hb⟩ := sm P (S.universal a) (S.universal j) v w
  have h := hb f (𝟙 _)
  have e := hb g (𝟙 _)
  have hf : (homotopy a).map f (S.a a) = sign i ((homotopy a).map g (S.a a)) :=
    swapOne S i a (by omega)
  rw [hf,tensorHom_id] at h
  rw [tensorHom_id] at e
  have step : (homotopy d).map (f ▷ S.S j ≫ v) w =
      sign i ((homotopy d).map (g ▷ S.S j ≫ v) w) := by
    rw [← h,← e]
    unfold sign
    split
    · rfl
    · rw [map_neg, AddMonoidHom.neg_apply]
  unfold w f g v at step
  erw [← evalComp,← evalComp,comp_whiskerRight,Category.assoc] at step
  unfold swapIn
  erw [← Category.assoc _ (S.S i ◁ _),← assocSplit S i 1 j a m d rfl hm (by omega),
    Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
    ← assocSplit S 1 i j a t d (by omega) ht (by omega)]
  exact step
end Split

section Real
open TowerRealization.FilteredSmash
variable {A B C : Sp.{u}} {X Y W : Ho.{u}}
  (a : cofObj P A) (b : cofObj P B) (c : cofObj P C)

lemma tc (a : cofObj P A) (b : cofObj P B) : cofObj P (letI := P.strict; A ⊗ B) := by
  let := P.model
  let := P.strict
  exact P.closedCof.prop_tensor A B a b

def packQ (a : cofObj P A) (b : cofObj P B) (f : X ⟶ orthQ.obj A) (g : Y ⟶ orthQ.obj B) :
    letI := P.strict
    letI := P.derived
    X ⊗ Y ⟶ orthQ.obj (A ⊗ B) :=
  letI := P.derived
  (f ⊗ₘ g) ≫ (tensorComparison P a b).hom

lemma packQ_assoc (f : X ⟶ orthQ.obj A) (g : Y ⟶ orthQ.obj B) (h : W ⟶ orthQ.obj C) :
    letI := P.strict
    letI := P.derived
    packQ (tc a b) c (packQ a b f g) h ≫ orthQ.map (α_ A B C).hom =
      (α_ X Y W).hom ≫ packQ a (tc b c) f (packQ b c g h) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := P.closedCof
  let := P.derived
  let := P.braiding
  let := P.descent
  exact pack_assoc (CofibrantObject.ι ⋙ orthQ) (A := ⟨A,a⟩) (B := ⟨B,b⟩) (G := ⟨C,c⟩) f g h

lemma packQ_swap (f : X ⟶ orthQ.obj A) (g : Y ⟶ orthQ.obj B) (h : W ⟶ orthQ.obj C) :
    letI := P.strict
    letI := P.sym
    letI := P.derived
    letI := P.braiding
    packQ a (tc b c) f (packQ b c g h) ≫ orthQ.map (swapIn A B C) =
      swapIn X Y W ≫ packQ b (tc a c) g (packQ a c f h) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := P.closedCof
  let := P.derived
  let := P.braiding
  let := P.descent
  exact pack_swap (CofibrantObject.ι ⋙ orthQ) (A := ⟨A,a⟩) (B := ⟨B,b⟩) (G := ⟨C,c⟩) f g h

lemma packQ_left (v : W ⟶ X) (f : X ⟶ orthQ.obj A) (g : Y ⟶ orthQ.obj B) :
    letI := P.derived
    packQ a b (v ≫ f) g = v ▷ Y ≫ packQ a b f g := by
  let := P.derived
  unfold packQ
  erw [← tensorHom_id,← Category.assoc,tensorHom_comp_tensorHom,Category.id_comp]

lemma packQ_right (v : W ⟶ Y) (f : X ⟶ orthQ.obj A) (g : Y ⟶ orthQ.obj B) :
    letI := P.derived
    packQ a b f (v ≫ g) = X ◁ v ≫ packQ a b f g := by
  let := P.derived
  unfold packQ
  erw [← id_tensorHom,← Category.assoc,tensorHom_comp_tensorHom,Category.id_comp]

variable (S : SphereSystem P)
def ev (S : SphereSystem P) (d : ℤ) (f : S.S d ⟶ orthQ.obj A) : (π d).obj A :=
  ((piIso d).app A).hom ((homotopy d).map f (S.a d))

lemma ev_map (d : ℤ) (f : S.S d ⟶ orthQ.obj A) (u : A ⟶ B) :
    (π d).map u (ev S d f) = ev S d (f ≫ orthQ.map u) := by
  unfold ev
  erw [← ConcreteCategory.comp_apply,← (piIso d).hom.naturality u,Functor.comp_map,
    ConcreteCategory.comp_apply,← evalComp]
  rfl

lemma ev_choose (d : ℤ) (f : S.S d ⟶ orthQ.obj A) :
    (representStrict S d (ev S d f)).choose = f := by
  apply (S.universal d _).1
  apply ((ConcreteCategory.isIso_iff_bijective _).mp ((piIso d).app A).isIso_hom).1
  exact (representStrict S d (ev S d f)).choose_spec

lemma cross_ev (n l m : ℤ) (e : m = n+l) (f : S.S (-n) ⟶ orthQ.obj A)
    (g : S.S (-l) ⟶ orthQ.obj B) :
    cross S a b n l m e (ev S _ f) (ev S _ g) =
      ev S (-m) ((S.split (-n) (-l) (-m) (by omega)).hom ≫ packQ a b f g) := by
  subst m
  let := P.strict
  let := P.derived
  unfold cross
  dsimp only
  rw [ev_choose,ev_choose]
  unfold strictEval ev packQ generator
  erw [CategoryTheory.Functor.map_id,Category.comp_id,evalComp _ (S.split _ _ _ _).hom]
end Real

section Suspension
open TowerRealization.FilteredSmash
variable {A B : Sp.{u}} {R : UnitCone P} {S : SphereSystem P}
  (J : Aligned R S) (a : cofObj P A) (b : cofObj P B)

def up (J : Aligned R S) (a : cofObj P A) (i d : ℤ) (e : d = 1+i)
    (f : S.S i ⟶ orthQ.obj A) : S.S d ⟶ orthQ.obj (suspended R a).Q :=
  (S.split 1 i d e).hom ≫ packQ R.toConeOver.cofQ a J.t.inv f

lemma up_comp (i d : ℤ) (e : d = 1+i) (f : S.S i ⟶ orthQ.obj A) :
    letI := P.derived
    up J a i d e f ≫ (productIso P R.toConeOver.cofQ a J.t (Iso.refl _)).hom =
      (S.split 1 i d e).hom ≫ S.S 1 ◁ f := by
  let := P.derived
  unfold up packQ productIso
  erw [Iso.trans_hom,Iso.symm_hom,tensorIso_hom,Iso.refl_hom,
    Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,tensorHom_comp_tensorHom,
    J.t.inv_hom_id,Category.comp_id,id_tensorHom]
  rfl

lemma up_δ (hs : HS.{u}) (i d : ℤ) (e : d = 1+i) (f : S.S i ⟶ orthQ.obj A) :
    δ (suspended R a).o hs d i (by omega) (ev S d (up J a i d e f)) = ev S i f := by
  have hd : d = i+1 := by omega
  subst hd
  have he : hs = S.cal.hs := Subsingleton.elim _ _
  subst hs
  let := P.derived
  let c := unitComparison R J.t a (i+1)
  let v := (homotopy i).map f (S.a i)
  have h : c.hom (ev S (i+1) (up J a i (i+1) e f)) =
      (unitDesuspend R J.t a S.cal.hs i).inv v := by
    erw [← J.shift]
    have s := TowerSpheres.suspendMap S.cal (S.split 1 i (i+1) e) (S.suspend i).symm f
    refine Eq.trans ?_ s.symm
    unfold c unitComparison ev
    erw [Iso.trans_hom,Iso.symm_hom,← ConcreteCategory.comp_apply,
      Iso.hom_inv_id_assoc,Functor.mapIso_hom,← evalComp,up_comp]
    rfl
  have hh := congrArg (fun z => (unitDesuspend R J.t a S.cal.hs i).hom z) h
  rw [hom_inv_apply] at hh
  have hv := congrArg (fun z => ((piIso i).app A).hom z) hh
  change ((piIso i).app A).hom (((piIso i).app A).inv
    (δ (suspended R a).o S.cal.hs (i+1) i rfl
      (c.inv (c.hom (ev S _ (up J a i (i+1) e f)))))) = ev S i f at hv
  erw [hom_inv_apply,inv_hom_apply] at hv
  exact hv

lemma up_surj (J : Aligned R S) (a : cofObj P A) (hs : HS.{u})
    (i d : ℤ) (e : d = 1+i) (x : (π d).obj (suspended R a).Q) :
    ∃ f : S.S i ⟶ orthQ.obj A, ev S d (up J a i d e f) = x := by
  obtain ⟨f,hf⟩ := representStrict S i (δ (suspended R a).o hs d i (by omega) x)
  refine ⟨f, (δ_bijective (suspended R a).o (suspended R a).null hs d i (by omega)).1 ?_⟩
  exact (up_δ J a hs i d e f).trans hf

lemma right_cone :
    letI := P.strict
    ∀ (r : Collapse ((suspended R a).i ▷ B) ((suspended R a).p ▷ B))
      (hs : HS.{u}) (d e : ℤ) (he : d = e+1),
      (π d).map (α_ R.Q A B).hom ≫ δ (suspended R (tc a b)).o hs d e he =
        δ r hs d e he := by
  let := P.strict
  intro r hs d e he
  have h := δ_nat r (suspended R (tc a b)).o (x := 𝟙 _) (y := (α_ R.B A B).hom)
    (z := (α_ R.Q A B).hom) (by
      change coneIn R A ▷ B ≫ _ = 𝟙 _ ≫ coneIn R (A ⊗ B)
      unfold coneIn
      erw [Category.id_comp,comp_whiskerRight,Category.assoc,
        associator_naturality_left,← Category.assoc]
      congr 1
      monoidal)
    (by exact associator_naturality_left R.p A B) hs d e he
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at h
  exact h

lemma left_cone :
    letI := P.strict
    letI := P.sym
    ∀ (r : Collapse (A ◁ (suspended R b).i) (A ◁ (suspended R b).p))
      (hs : HS.{u}) (d e : ℤ) (he : d = e+1),
      (π d).map (swapIn A R.Q B) ≫ δ (suspended R (tc a b)).o hs d e he =
        δ r hs d e he := by
  let := P.strict
  let := P.sym
  have nat {X Y : Sp.{u}} (g : X ⟶ Y) :
      A ◁ (g ▷ B) ≫ swapIn A Y B = swapIn A X B ≫ g ▷ (A ⊗ B) := by
    simpa only [id_tensorHom,tensorHom_id,id_whiskerRight,MonoidalCategory.whiskerLeft_id] using
      swapIn_nat (𝟙 A) g (𝟙 B)
  intro r hs d e he
  have h := δ_nat r (suspended R (tc a b)).o (x := 𝟙 _) (y := swapIn A R.B B)
    (z := swapIn A R.Q B) (by
      change A ◁ coneIn R B ≫ _ = 𝟙 _ ≫ coneIn R (A ⊗ B)
      unfold coneIn
      erw [Category.id_comp,MonoidalCategory.whiskerLeft_comp,Category.assoc,
        nat,← Category.assoc,swapIn_unit]
      rfl)
    (nat R.p) hs d e he
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at h
  exact h
end Suspension

section SuspendProducts
variable {A B : Sp.{u}} {R : UnitCone P} {S : SphereSystem P}
  (J : Aligned R S) (a : cofObj P A) (b : cofObj P B)

lemma suspendedFirst (i j m t d : ℤ) (hm : m = 1+i) (ht : t = i+j) (hd : d = m+j)
    (f : S.S i ⟶ orthQ.obj A) (g : S.S j ⟶ orthQ.obj B) :
    letI := P.strict
    (π d).map (α_ R.Q A B).hom
      (ev S d ((S.split m j d hd).hom ≫ packQ (suspended R a).cofQ b (up J a i m hm f) g)) =
    ev S d (up J (tc a b) t d (by omega) ((S.split i j t ht).hom ≫ packQ a b f g)) := by
  let := P.strict
  let := P.derived
  erw [ev_map]
  apply congrArg (ev S d (A := (suspended R (tc a b)).Q))
  unfold up
  erw [packQ_left,packQ_right,Category.assoc,Category.assoc,
    packQ_assoc R.toConeOver.cofQ a b,← Category.assoc (_ ▷ _),← Category.assoc,
    assocSplit S 1 i j m t d hm ht (by omega),Category.assoc]
  rfl

lemma suspendedSecond (sm : smashPairings.{u}) (i j m t d : ℤ)
    (hm : m = 1+j) (ht : t = i+j) (hd : d = i+m)
    (f : S.S i ⟶ orthQ.obj A) (g : S.S j ⟶ orthQ.obj B) :
    letI := P.strict
    letI := P.sym
    (π d).map (swapIn A R.Q B)
      (ev S d ((S.split i m d hd).hom ≫ packQ a (suspended R b).cofQ f (up J b j m hm g))) =
    sign i (ev S d (up J (tc a b) t d (by omega) ((S.split i j t ht).hom ≫ packQ a b f g))) := by
  let := P.strict
  let := P.sym
  let := P.derived
  let := P.braiding
  let v := packQ R.toConeOver.cofQ (tc a b) J.t.inv (packQ a b f g)
  have w := swapSplit S sm i j m t d hm ht (by omega)
  have h := congrArg (fun x => ((piIso d).app _).hom ((homotopy d).map v x)) w
  erw [sign_map,sign_map,← evalComp,← evalComp] at h
  erw [ev_map]
  unfold up
  erw [packQ_right,packQ_right R.toConeOver.cofQ (tc a b),Category.assoc,
    Category.assoc,packQ_swap a R.toConeOver.cofQ b]
  simp only [Category.assoc] at h
  exact h

lemma suspensionTest (sm : smashPairings.{u}) (R : UnitCone P) (J : Aligned R S)
    {A : Sp.{u}} (a : cofObj P A) : SuspensionTest S (suspended R a) := by
  let := P.strict
  let := P.sym
  constructor
  · intro B b r hs n l x y
    obtain ⟨f,rfl⟩ := up_surj J a hs (-(n+1)) (-n) (by omega) x
    obtain ⟨g,rfl⟩ := representStrict S (-l) y
    have h := suspendedFirst J a b (-(n+1)) (-l) (-n) (-(n+l+1)) (-(n+l))
      (by omega) (by omega) (by omega) f g
    erw [← right_cone a b r hs,ConcreteCategory.comp_apply,
      cross_ev (suspended R a).cofQ b S n l (n+l) rfl (up J a _ _ _ f) g,
      h,up_δ,up_δ,cross_ev a b S (n+1) l (n+l+1) (by omega) f g]
  · intro B b r hs n l x y
    obtain ⟨f,rfl⟩ := representStrict S (-n) x
    obtain ⟨g,rfl⟩ := up_surj J a hs (-(l+1)) (-l) (by omega) y
    have h := suspendedSecond J b a sm (-n) (-(l+1)) (-l) (-(n+l+1)) (-(n+l))
      (by omega) (by omega) (by omega) f g
    erw [← left_cone b a r hs,ConcreteCategory.comp_apply,
      cross_ev b (suspended R a).cofQ S n l (n+l) rfl f (up J a _ _ _ g),
      h,sign_map,up_δ,up_δ,cross_ev b a S n (l+1) (n+l+1) (by omega) f g]
    simp only [sign,even_neg]
end SuspendProducts

lemma tensorSystems (P : Presentation.{u}) (tests : sphereTests.{u}) (pres : preserves.{u}) (sm : smashPairings.{u}) :
    ∃ S : SphereSystem P, TensorBoundary S := by
  obtain ⟨S⟩ := TowerSpheres.sphereSystems P tests (fun h => pres h)
  obtain ⟨R⟩ := unitConeExists P
  obtain ⟨S',⟨J⟩⟩ := alignedSystems R S
  exact ⟨S', ofSuspensionTests S' (fun A a => ⟨_,suspensionTest sm R J a⟩)⟩

lemma lifts (law : TensorBoundary S) (rep : Represents S T h i k μ) : Lifts μ := by
  apply liftsOfPositive
  intro t p q n l x y hx hy
  let N := (p+1+t)+(q+1+t)
  obtain ⟨U,V,O,⟨pair⟩⟩ := T.windows N
  obtain ⟨A⟩ := longExists U p (p+1+t) (by omega) (by omega)
  obtain ⟨B'⟩ := longExists V q (q+1+t) (by omega) (by omega)
  obtain ⟨C⟩ := longExists O (p+q) (p+q+1+t) (by omega) (by omega)
  let I := A.segment h (by omega) n
  let J := B'.segment i (by omega) l
  let R := C.segment k (by omega) (n+l)
  obtain ⟨w,hw⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨a,rfl,_⟩ := I.represent x w hw
  obtain ⟨b,rfl,_⟩ := J.represent y v hv
  obtain ⟨z,hz,eq⟩ := relativeSmash law rep pair t p q n l (by omega) (by omega) A B' C a b
  refine ⟨I.δ a,J.δ b,R.δ z,I.natural a,J.natural b,?_,?_⟩
  · have d := R.natural z
    erw [hz] at d
    exact d
  · erw [eq,sub_self]
    exact Bzero

theorem boundary : TowerBoundarySpec.boundary.{u} := by
  intro make st lead pres tests sm P E R F
  obtain ⟨S,law⟩ := tensorSystems P tests pres sm
  obtain ⟨A,h,real⟩ := TowerRealization.realization make st lead pres F
  refine ⟨S,A,h,?_⟩
  intro X Y W D G H m
  obtain ⟨T⟩ := real D G H m
  obtain ⟨μ,r⟩ := represents S T (h X D) (h Y G) (h W H) sm
  exact ⟨T,μ,r,lifts law r⟩

end IndexGeometry.TOP05.TowerBoundary

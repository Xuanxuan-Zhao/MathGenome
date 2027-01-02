import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result7_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrdinaryLaw
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result6_3

noncomputable section
namespace IndexGeometry.TOP05.Law
open LawSpec MvPowerSeries
variable {A : Type} [CommRing A]
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

lemma substitute {σ : Type} (b : A) (x y : MvPowerSeries σ A)
    (h : HasSubst ![x,y]) :
    (mult b).subst ![x,y] = x + y + C b * (x*y) := by
  simp [mult,subst_add h,subst_mul h,subst_X h]

lemma formal (b : A) : ∃ F : FormalGroup A, F.IsComm ∧ F.toPowerSeries = mult b := by
  have lin := TensorLaw.linear (mult b)
    (by rw [substitute _ _ _ .X_zero]; simp)
    (by rw [substitute _ _ _ .zero_X]; simp)
  have hz : constantCoeff (mult b) = 0 := by simp [mult]
  refine ⟨⟨mult b,hz,lin.1,lin.2,?_⟩,⟨?_⟩,rfl⟩
  · obtain l := HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 hz
    obtain r := HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 hz
    rw [substitute _ _ _ l, substitute _ _ _ r, substitute _ _ _ .X_X, substitute _ _ _ .X_X]
    ring
  · simp [mult,subst_add .X_X,subst_mul .X_X,subst_X .X_X,add_comm,mul_comm]

open OrientationSpec (pSeries HasHeight)

lemma stepSeries (F : FormalGroup A) (n : ℕ) :
    pSeries F (n+1) = F.toPowerSeries.subst ![pSeries F n,PowerSeries.X] := by
  rfl

lemma additive (F : FormalGroup A) (e : F.toPowerSeries = X 0 + X 1) (n : ℕ) :
    pSeries F n = (n : MvPowerSeries Unit A) * X () := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; rfl
  | succ n ih =>
    have h : HasSubst ![(n : MvPowerSeries Unit A) * X (), X ()] :=
      hasSubst_of_constantCoeff_nilpotent (by simp)
    rw [stepSeries,e,ih]
    change subst ![(n : MvPowerSeries Unit A) * X (), X ()] (X 0 + X 1) = _
    rw [subst_add h,subst_X h,subst_X h]
    simp [add_mul]

lemma formula (F : FormalGroup A) (b c : A) (e : F.toPowerSeries = mult b)
    (bc : b*c = 1) (n : ℕ) :
    pSeries F n = (C c * ((1 + C b * X ())^n - 1) : MvPowerSeries Unit A) := by
  induction n with
  | zero => rw [pow_zero,sub_self,mul_zero]; rfl
  | succ n ih =>
    have h : HasSubst ![(C c * ((1 + C b * X ())^n - 1) : MvPowerSeries Unit A), X ()] :=
      hasSubst_of_constantCoeff_nilpotent (by simp)
    rw [stepSeries,e,ih]
    change (mult b).subst ![_, X ()] = _
    rw [substitute _ _ _ h,pow_succ]
    have eq : (C b : MvPowerSeries Unit A) * C c = 1 := by rw [← map_mul,bc,map_one]
    linear_combination -(X () : MvPowerSeries Unit A) * eq

lemma modFormula (p : ℕ) [Fact p.Prime] [CharP A p] [Nontrivial A]
    (F : FormalGroup A) (b c : A) (e : F.toPowerSeries = mult b) (bc : b*c = 1) :
    pSeries F p = PowerSeries.C (b^(p-1)) * PowerSeries.X ^ p ∧ HasHeight F p 1 := by
  haveI : CharP (MvPowerSeries Unit A) p := charP_of_injective_ringHom (f := C) C_injective p
  have eq : c * b^p = b^(p-1) := by
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    rw [← pow_sub_one_mul hp, mul_comm _ b, ← mul_assoc, mul_comm c, bc, one_mul]
  have s : pSeries F p = PowerSeries.C (b^(p-1)) * PowerSeries.X ^ p := by
    rw [formula F b c e bc,add_pow_char,one_pow,add_sub_cancel_left,mul_pow,
      ← map_pow,← mul_assoc,← map_mul,eq]
    rfl
  have u : IsUnit (b^(p-1)) := (show IsUnit b from ⟨⟨b,c,bc,(mul_comm _ _).trans bc⟩,rfl⟩).pow _
  refine ⟨s,.inr ⟨1,by simp,?_,?_⟩⟩
  · intro n hn
    rw [pow_one] at hn
    rw [s,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,ite_eq_right hn.ne,mul_zero]
  · rw [pow_one,s,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_self,mul_one]
    exact ⟨u.ne_zero,u⟩

theorem calculations : computations := by
  obtain ⟨F,comm,hF⟩ := formal beta
  have bc : beta * inverse = 1 := by
    rw [beta,inverse,← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
  refine ⟨F,comm,hF,bc,fun n => ⟨additive _ rfl _,formula F _ _ hF bc _⟩,?_⟩
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  haveI ch : CharP (LaurentPolynomial (ZMod p)) p :=
    ((LaurentPolynomial.C : ZMod p →+* LaurentPolynomial (ZMod p)).charP_iff_charP p).mp inferInstance
  haveI : CharP (MvPowerSeries Unit (ZMod p)) p := charP_of_injective_ringHom (f := C) C_injective p
  have eb : reduce p beta = LaurentPolynomial.T 1 := by
    unfold reduce beta LaurentPolynomial.T
    rw [AddMonoidAlgebra.mapRingHom_single,map_one]
  have ek : (F.map (reduce p)).toPowerSeries = mult (reduce p beta) := by simp [hF,mult]
  let a := (FormalGroup.𝔾ₐ (R := ℤ)).map (Int.castRingHom (ZMod p))
  have ea : a.toPowerSeries = (X (R := ZMod p) 0 + X (R := ZMod p) 1) := by simp [a]
  have az : pSeries a p = 0 := by rw [additive a ea,CharP.cast_eq_zero _ p,zero_mul]
  exact ⟨⟨hp⟩,ch,az,.inl ⟨rfl,az⟩,eb,eb.symm ▸ LaurentPolynomial.isUnit_T 1,ek,
    modFormula p _ _ (reduce p inverse) ek (by rw [← map_mul,bc,map_one])⟩

open JointTopology JointTopology.Bundles ProjectiveK BundleKSpec Products ProductOperator ProductSpec
open ComplexProjectiveSpec TensorSpec CoordinateSpec BundleGroup
open scoped TensorProduct
section Compact
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

lemma lineTensor (L : UniversalLine) (d : L.rank = 1)
    {W : Type} [TopologicalSpace W] (k : C(Y,W)) (f g h : C(W,P)) (e : ((L.pullback f).tensor (L.pullback g)).Iso (L.pullback h)) :
    times Y (ofBundle ((plane L d).pullback (f.comp k))) (ofBundle ((plane L d).pullback (g.comp k))) =
      ofBundle ((plane L d).pullback (h.comp k)) := by
  let E  := (plane L d).pullback (f.comp k)
  let G  := (plane L d).pullback (g.comp k)
  let H  := (plane L d).pullback (h.comp k)
  let a (y : Y) := ((L.pullback f).tensorEquiv (L.pullback g) (k y)).trans (e.equiv (k y))
  rw [times_eq,cross_of,pb_of]
  apply value_of_continuous (E := (box E G).pullback (diag Y)) (V := H)
    (fun y => (coord E G (y,y)).symm.trans (a y))
  intro Z _ x hx v hv
  let p := fun z => (x z,x z)
  refine box_test (H := H) (E := E) (G := G) (p := p) (hx.prodMk hx) hx
    (fun z => ((coord E G (p z)).symm.trans (a (x z))).toLinearMap)
    ?_ v ((pulled (box E G) (diag Y) x hx v).mp hv)
  intro u w hu hw
  simp only [pureBox]
  have pass (i : C(W,P)) (b : ∀ z, L.E (i (k (x z)))) :
      Good ((plane L d).pullback (i.comp k)) x b ↔
        Continuous (fun z => (⟨k (x z),b z⟩ : (L.pullback i).Total)) :=
    (pulled (plane L d) (i.comp k) x hx b).trans
      ((planeGood L d _ ((i.comp k).continuous.comp hx) b).trans
        (vPull L i (fun z => k (x z)) (k.continuous.comp hx) b).symm)
  change Good H x (fun z => a (x z) ((coord E G (p z)).symm
    (coord E G (p z) (u z ⊗ₜ[ℂ] w z))))
  simp only [LinearEquiv.symm_apply_apply]
  apply (pass h _).mpr
  exact e.continuous.comp (pure_cont (L.pullback f) (L.pullback g)
    (fun z => k (x z)) (k.continuous.comp hx) u w ((pass f u).mp hu) ((pass g w).mp hw))
end Compact

open CategoryTheory JointGeometry.Spectra.Specs PeriodicTheory RelativeSequence PeriodicSpec
open PeriodicTheory.GradedComparison (IsoFamily fm)
open P202.Cellular TriangleSpec

lemma evenChart {t : Binary.{0}} {c : PeriodicTheory.Chart} {h : PairNice} {m : Internal}
    {e : Compare.{0}} {r : ProductSpec.Pull.{0}} {b : ProductSpec.Product.{0}}
    (gr : Graded e r b t)
    (hm : ∀ P q u i j v w l x y, m P q u (c _ (h P) q i v x) (c _ (h P) u j w y) =
      c _ (h P) (q+u) (i+j) l (Products.cup e r b P i j x y)) :
    EvenProduct t c h m := by
  intro Y _ _ _
  obtain ⟨a,p,hp,ha,mul,_⟩ := gr.absoluteRing Y
  refine ⟨a,p,hp,ha,?_⟩
  intro i j x y
  rw [hm _ _ _ 0 0 _ _ (by unfold Valid degree; omega)]
  congr 1
  apply a.injective
  rw [mul,a.apply_symm_apply,a.apply_symm_apply,a.apply_symm_apply]

lemma tensorCalc (T : UniversalLine) (d : T.dual.rank = 1)
    (V : ProductSpace 2) (m : C(V.X,P)) (hm : Tensor T.dual V m)
    (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (k : C(Y,V.X)) :
    let x := fun i => orientation T d ((projection V i).comp k)
    orientation T d (m.comp k) = x 0 + x 1 + times Y (x 0) (x 1) := by
  obtain ⟨e⟩ := hm
  let a := ofBundle ((plane T.dual d).pullback ((projection V 0).comp k))
  let b := ofBundle ((plane T.dual d).pullback ((projection V 1).comp k))
  change _ - line Y = a - line Y + (b - line Y) + times Y (a - line Y) (b - line Y)
  rw [← lineTensor T.dual d k _ _ _ e]
  change times Y a b - _ = _
  have right (z : K0 Y) : times Y z (line Y) = z := (tensorRing.comm _ _).trans (tensorRing.unit _)
  simp only [map_sub, AddMonoidHom.sub_apply,tensorRing.unit,right]
  abel

theorem nice : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X], Nice (pointed X) :=
  fun X _ _ _ => ⟨(plusGood X).compact,(plusGood X).sep⟩
def forgetK0 : Forget := fun X _ _ _ => (plusIso X).choose

lemma incl_eq {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (z : RelativeSequence.R (pointed X)) :
    let := (nice X).1
    let := (nice X).2
    forgetK0 X z = pb (⟨Sum.inl,continuous_inl⟩ : C(X,pointed X)) z.val := by
  let := (nice X).1
  let := (nice X).2
  obtain ⟨p,hp,he⟩ := (plusIso X).choose_spec
  rw [forgetK0,he,(BundleGroup.pull _).unique hp (pb_of _)]

lemma orientation_pull {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (T : UniversalLine)
    (d : T.dual.rank = 1) (f : C(X,Y)) (g : C(Y,P)) :
    pb f (orientation T d g) = orientation T d (g.comp f) := by
  unfold orientation
  rw [map_sub,pb_of,(tensorRing.natural f _ (pb_of f)).1]
  apply congrArg (· - line X)
  apply BundleK.ofBundle_iso
  refine BundleGroup.isoOf (fun _ => LinearEquiv.refl _ _) ?_
  intro Z _ x hx a
  erw [pulled _ f x hx,pulled (plane T.dual d) g _ (f.continuous.comp hx),
    pulled (plane T.dual d) (g.comp f) x hx]
  rfl

section Stable
variable {Z : OrthogonalSpec.Seq.{0}} [Preadditive CentralSpec.Periodic.Cat]
    (E : IsoFamily Z) (c : PeriodicTheory.Chart)
    (T : UniversalLine) (d : T.dual.rank = 1)
abbrev coordinate {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hx : FiniteBased (pointed X)) (h : IsCGWH (pointed X)) (f : C(X,P)) :=
  E 2 _ hx h (c _ (nice X) 2 0 (by unfold Valid; decide) ((forgetK0 X).symm (orientation T d f)))

def Natural (p : Pulls) : Prop :=
  ∀ q {X Y : PeriodicTheory.B} hx hy h k l o (f : BasedMap X Y) z,
    E q X hx h (p q l o f z) = L.map (fm h k f) ≫ E q Y hy k z

lemma coord_pull {t b p s} (hc : Extension t b c p s) (nat : Natural E p)
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] hx hy h k
    (f : C(X,Y)) (g : C(Y,P)) :
    L.map (fm h k (LawSpec.plus f)) ≫ coordinate E c T d hy k g =
      coordinate E c T d hx h (g.comp f) := by
  let := (nice X).1
  let := (nice X).2
  let := (nice Y).1
  let := (nice Y).2
  obtain ⟨r,⟨m,hm,hr⟩,he⟩ := hc.pull 2 (nice X) (nice Y) (LawSpec.plus f) 0 (by unfold Valid; decide)
  change BundleKSpec.Group ℂ (pointed Y) →+ BundleKSpec.Group ℂ (pointed X) at m
  unfold coordinate
  rw [← nat 2 hx hy h k (nice X) (nice Y),he]
  apply congrArg (E 2 _ hx h)
  apply congrArg (c _ (nice X) 2 0 _)
  apply (forgetK0 X).injective
  rw [AddEquiv.apply_symm_apply, ← orientation_pull T d f g]
  have hpb (z : RelativeSequence.R (pointed Y)) :
      forgetK0 X (r z) = pb f (forgetK0 Y z) := by
    rw [incl_eq,hr,incl_eq]
    have em : m = pb (LawSpec.plus f).hom := (BundleGroup.pull (LawSpec.plus f).hom).unique hm (pb_of _)
    rw [em,pb_comp f]
    exact pb_comp (⟨Sum.inl,continuous_inl⟩ : C(X,pointed X)) (LawSpec.plus f).hom z.val
  rw [hpb,AddEquiv.apply_symm_apply]

open Set CategoryTheory.Limits JointGeometry.StableModels JointGeometry.StableModels.Specs
open TelescopeSpec (J next step Tel)
open JointTopology.Bundles.Grass.Schubert (embedding_plane)
open scoped Classical

lemma finiteStage (n : ℕ) : FiniteBased (pointed (CPn n)) ∧ IsCGWH (pointed (CPn n)) := by
  obtain ⟨S,_⟩ := LineSpaces.complexCells
  obtain ⟨_,_,_,_,C,_⟩ := S.stages (n+1)
  letI := S.cw
  letI := C
  exact ⟨⟨(nice _).1,(Incidence.plusObj (CPn n)).2⟩,(Incidence.plusObj (CPn n)).1⟩

lemma stageFactor {X : Type} [TopologicalSpace X] [CompactSpace X] (f : C(X,P)) :
    ∃ n, ∃ g : C(X,CPn n), (stage n).comp g = f := by
  obtain ⟨n,hn⟩ := Coordinate.boundedCompact _ (isCompact_range f.continuous)
  choose g hg using fun x => hn (mem_range_self (f := f) x)
  have eq : stage n ∘ g = f := funext hg
  have cont : Continuous g := (embedding_plane ℂ 1 (n+1)).continuous_iff.mpr
    (show Continuous (stage n ∘ g) by rw [eq]; exact f.continuous)
  exact ⟨n,⟨g,cont⟩,ContinuousMap.ext hg⟩

abbrev cg (n : ℕ) := (finiteStage n).2
open FinitePowersSpec IncidenceSpec Couples
lemma vanish {X : FinCW.{0}} {G : Geometry X} {D : Cohomology.Theory.{0}}
    (A : CoPage Incidence.star D G) (hl : AHSS.CoLimit A)
    (h : ∀ p, Subsingleton (A.C.E p 1)) : Subsingleton (D.H 1 (AHSS.whole G)) := by
  obtain ⟨f,hf,_,F,he,ha⟩ := hl
  obtain ⟨_,ex⟩ := FinitePowers.target_transport F (fun q => D.H q (AHSS.whole G)) f ha he
  obtain ⟨b,hb⟩ := F.bounded 1
  have aux (m : ℕ) (p : ℤ) (hp : b ≤ p + m) (x : A.C.D p 1) : x = 0 := by
    induction m generalizing p with
    | zero => exact hb p (by omega) x
    | succ m ih =>
      obtain ⟨y,rfl⟩ := (ij x).mp ((h p).elim _ _)
      rw [ih (p+1) (by omega) y,map_zero]
  obtain ⟨l,el⟩ := ex 1
  letI : Subsingleton (A.C.D l 1) := ⟨fun x y =>
    (aux (b-l).toNat l (by omega) x).trans (aux (b-l).toNat l (by omega) y).symm⟩
  exact (el l le_rfl).2.subsingleton

lemma evenCells {n : Exp 2} {X : FinCW.{0}} (I : FinitePowers.CellIndex n X)
    (D : Cohomology.Theory.{0})
    (ho : ∀ k : ℤ, Subsingleton (D.H (1-2*k) Incidence.star)) :
    Subsingleton (D.H 1 (AHSS.whole (Incidence.geometry X))) := by
  obtain ⟨δ,hδ⟩ := Incidence.coherentSigns.{0}
  let G := Incidence.geometry X
  let A := Incidence.coPage G δ D (hδ _)
  apply vanish A (AHSS.coLimit G δ D (hδ _))
  intro p
  by_cases hp : p < 0
  · have sub := D.reduced 1 (G.L p).obj (AHSS.collapsed _ (fun _ hz =>
      (AHSS.emptySk X hp hz).elim))
    exact ⟨fun x y => (A.b p 1).injective (sub.elim _ _)⟩
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, p = k := ⟨p.toNat,by omega⟩
  let e := (A.e k 1 (1-k) (by omega)).trans
    (Incidence.coCoordinates X k (D.H (1-k) Incidence.star)).symm
  refine ⟨fun x y => e.injective (funext fun i => ?_)⟩
  have eq := (I.layer k i).property
  unfold weight at eq
  have ss : Subsingleton (D.H (1-k) Incidence.star) := by rw [← eq]; exact ho _
  exact ss.elim _ _

include E c in
lemma oddBox {n : Exp 2} {X : FinCW.{0}} (I : FinitePowers.CellIndex n X) :
    Subsingleton (PeriodicSpec.Maps Z (pointed X.X) (Incidence.plusObj X.X).1 1) := by
  have coeff (k : ℤ) : Subsingleton (PeriodicSpec.Maps Z IncidenceSpec.pt Incidence.pointObj.1 (1-2*k)) := by
    let S := IncidenceSpec.pt.{0}
    have fin : FiniteBased S := ⟨(nice PUnit).1,Incidence.pointObj.2⟩
    have sub : Subsingleton (PeriodicTheory.H 1 S) :=
      by
        letI : Unique (CPn 0) := ⟨⟨origin⟩,fun _ => Subsingleton.elim _ _⟩
        exact transportOdd (show CPn 0 ≃ₜ (PUnit : Type) from ⟨Equiv.ofUnique _ _,continuous_const,continuous_const⟩) pointOdd
    have sub' := (c S (nice PUnit) 1 1 (by unfold Valid; decide)).injective.subsingleton
    have ss := (c S (nice PUnit) (1-2*k) 1 (by unfold Valid; omega)).surjective.subsingleton
    exact (E (1-2*k) S fin Incidence.pointObj.1).toEquiv.surjective.subsingleton
  obtain ⟨pa,rep⟩ := Exactness.cohomological.{0}
  obtain ⟨D,e,_⟩ := rep Z
  suffices Subsingleton (D.H 1 (AHSS.whole (Incidence.geometry X))) from
    (e 1 (AHSS.whole (Incidence.geometry X))).surjective.subsingleton
  apply evenCells I
  intro k
  have ss2 := coeff k
  exact (e (1-2*k) Incidence.star).toEquiv.injective.subsingleton

open Cohomology
open Exactness (free)
open Coordinate (embed into stepMap stageCompact embed_inj coverCompact)
set_option maxHeartbeats 2500000 in
lemma boxDetect (A : ℕ → Cohomology.CW.{0}) (W : Cohomology.CW.{0})
    (i : ∀ k, BasedMap (A k).val (A (k+1)).val)
    (j : ∀ k, BasedMap (A k).val W.val)
    (comm : ∀ k, (j (k+1)).comp (i k) = j k)
    (emb : ∀ k, Topology.IsClosedEmbedding (j k).hom)
    (cover : ∀ z : W.val, ∃ k, z ∈ Set.range (j k).hom)
    (finalTop : ∀ s : Set W.val, (∀ k, IsClosed ((j k).hom ⁻¹' s)) → IsClosed s)
    (odd : ∀ k, Subsingleton (PeriodicSpec.Maps Z (A k).val (A k).property.1 1))
    (x y : PeriodicSpec.Maps Z W.val W.property.1 2)
    (eq : ∀ k, L.map (Exactness.fm (X := A k) (Y := W) (j k)) ≫ x =
      L.map (Exactness.fm (X := A k) (Y := W) (j k)) ≫ y) : x = y := by
  let m : ∀ k, free (A k) ⟶ free (A (k+1)) := fun k => Exactness.fm (i k)
  let down : J.{0} ⥤ ℕ := (show Monotone (ULift.down : J.{0} → ℕ) from fun _ _ h => h).functor
  let D := down ⋙ CategoryTheory.Functor.ofSequence m
  have hm (k : J.{0}) : D.map (step k) = m k.down :=
    CategoryTheory.Functor.ofSequence_map_homOfLE_succ m k.down
  let l : ∀ k, D.obj k ⟶ free W := fun k => Exactness.fm (j k.down)
  have hl : ∀ k, D.map (step k) ≫ l (next k) = l k := by
    intro k
    rw [hm]
    change m k.down ≫ Exactness.fm (j (k.down+1)) = Exactness.fm (j k.down)
    rw [← comm k.down]
    apply ObjectProperty.hom_ext
    exact (suspensionSpectrumStrictAdjunction (A k.down).val _).injective rfl
  let cone : Cocone D := ⟨free W,⟨l,by
    intro a b f
    refine Telescope.natural (F := D) (G := (Functor.const _).obj (free W)) l ?_ f
    intro k
    exact (hl k).trans (Category.comp_id _).symm⟩⟩
  have tel : Tel (D ⋙ L) (L.mapCocone cone) :=
    Telescope.cwUnions D cone (fun k => ⟨ExactSpec.space (A k.down),rfl⟩) ⟨ExactSpec.space W,rfl⟩
      (fun k => emb k.down) (fun z => (cover z).elim
        fun k h => ⟨⟨k⟩,h⟩) (fun s h => finalTop s fun k => h ⟨k⟩)

  apply sub_eq_zero.mp
  apply Coordinate.detect tel Z 1
  · intro k a
    exact ⟨0,(odd k.down).elim _ _⟩
  · intro k
    rw [Preadditive.comp_sub]
    exact sub_eq_zero.mpr (eq k.down)

include E c in
set_option maxHeartbeats 3000000 in
lemma detectTests (V : ProductSpace 2) [CWStructure V.X]
    (x y : PeriodicSpec.Maps Z (pointed V.X) V.cw.1 2)
    (eq : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      FiniteBased (pointed X) → ∀ h (f : C(X,V.X)),
      L.map (fm h V.cw.1 (LawSpec.plus f)) ≫ x = L.map (fm h V.cw.1 (LawSpec.plus f)) ≫ y) : x = y := by
  choose X e he using fun n : Exp 2 => FinitePowers.finite_model n (by decide)
  let Y : ∀ n : Exp 2, Stage n := fun n => ⟨X n,e n,Incidence.geometry _⟩
  refine boxDetect (stageObj Y) (whole V) (stepMap Y) (into V Y)
    (Coordinate.into_comp V Y) ?_ ?_ ?_ ?_ x y ?_
  · intro k
    letI := stageCompact Y k
    letI : CompactSpace (stageObj Y k).val := inferInstanceAs (CompactSpace ((Y (bound 2 k)).X.X ⊕ (PUnit : Type)))
    letI : T2Space (whole V).val := inferInstanceAs (T2Space (V.X ⊕ (PUnit : Type)))
    apply (into V Y k).hom.continuous.isClosedEmbedding
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (embed_inj V Y k (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · rintro (z|z)
    · obtain ⟨k,h⟩ := coverCompact V Y {z} isCompact_singleton
      obtain ⟨a,rfl⟩ := h (mem_singleton z)
      exact ⟨k,.inl a,rfl⟩
    · exact ⟨0,.inr z,rfl⟩
  · intro s hs
    apply isClosed_sum_iff.mpr
    refine ⟨(CWStructure.weak_topology _).mpr ?_,Set.toFinite _ |>.isClosed⟩
    intro n c
    let f := characteristic V.X n c
    obtain ⟨k,hk⟩ := coverCompact V Y _ (isCompact_range f.continuous)
    letI := stageCompact Y k
    have h := (isClosed_sum_iff.mp (hs k)).1
    let t := Sum.inl ⁻¹' s
    have closed : IsClosed (embed V Y k '' (embed V Y k ⁻¹' t)) :=
      (embed V Y k).continuous.isClosedMap _ h
    have eq : f ⁻¹' t = f ⁻¹' (embed V Y k '' (embed V Y k ⁻¹' t)) := by
      rw [image_preimage_eq_inter_range,preimage_inter,preimage_eq_univ_iff.mpr hk,inter_univ]
    rw [← show f ⁻¹' t = characteristic V.X n c ⁻¹' (Sum.inl ⁻¹' s) from rfl,eq]
    exact closed.preimage f.continuous


  · intro k
    exact oddBox E c (he (bound 2 k)).1.choose
  · intro k
    letI := stageCompact Y k
    exact eq _ ⟨(nice _).1,(Incidence.plusObj _).2⟩ _ (embed V Y k)

abbrev inc (n : ℕ) := ComplexProjective.inc (Nat.le_succ n)
lemma free_comp {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    (h : IsCGWH (pointed X)) (k : IsCGWH (pointed Y)) (l : IsCGWH (pointed W))
    (f : C(X,Y)) (g : C(Y,W)) :
    fm h k (LawSpec.plus f) ≫ fm k l (LawSpec.plus g) = fm h l (LawSpec.plus (g.comp f)) := by
  apply ObjectProperty.hom_ext
  apply (suspensionSpectrumStrictAdjunction (pointed X) _).injective
  change (LawSpec.plus g).comp (LawSpec.plus f) = LawSpec.plus (g.comp f)
  ext z
  cases z <;> rfl

include E in
set_option maxHeartbeats 2400000 in
lemma extendStages [CWStructure P] (g : IsCGWH (pointed P))
    (v : ∀ n, PeriodicSpec.Maps Z (pointed (CPn n)) (cg n) 2)
    (hv : ∀ n, L.map (fm (cg n) (cg (n+1)) (LawSpec.plus (inc n))) ≫ v (n+1) = v n) :
    ∃! x : PeriodicSpec.Maps Z (pointed P) g 2,
      ∀ n, L.map (fm (cg n) g (LawSpec.plus (stage n))) ≫ x = v n := by
  let A n := Free (pointed (CPn n)) (cg n)
  let m : ∀ k, A k ⟶ A (k+1) := fun k => fm _ _ (LawSpec.plus (inc k))
  let down : J.{0} ⥤ ℕ := (show Monotone (ULift.down : J.{0} → ℕ) from fun _ _ h => h).functor
  let D := down ⋙ CategoryTheory.Functor.ofSequence m
  have hm (k : J.{0}) : D.map (step k) = m k.down :=
    CategoryTheory.Functor.ofSequence_map_homOfLE_succ m k.down
  let l : ∀ k, D.obj k ⟶ Free (pointed P) g := fun k => fm _ _ (LawSpec.plus (stage k.down))
  have hl (k) : D.map (step k) ≫ l (next k) = l k := by
    rw [hm]
    exact free_comp (cg k.down) (cg (k.down+1)) g (inc k.down) (stage (k.down+1))
  let cone : Cocone D := ⟨_,⟨l,by
    intro a b f
    refine Telescope.natural (F := D) (G := (Functor.const _).obj (Free (pointed P) g)) l ?_ f
    intro k
    exact (hl k).trans (Category.comp_id _).symm⟩⟩
  have tel : Tel (D ⋙ L) (L.mapCocone cone) := by
    refine Telescope.cwUnions D cone (fun k => ⟨⟨_,cg k.down⟩,rfl⟩) ⟨⟨_,g⟩,rfl⟩ ?_ ?_ ?_
    · intro k
      let := (nice (CPn k.down)).1
      let : T2Space (pointed P) := inferInstanceAs (T2Space (P ⊕ (PUnit : Type)))
      apply (LawSpec.plus (stage k.down)).hom.continuous.isClosedEmbedding
      rintro (a|a) (b|b) h
      · exact congrArg Sum.inl ((embedding_plane ℂ 1 (k.down+1)).injective (Sum.inl.inj h))
      · cases h
      · cases h
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
    · change ∀ z : pointed P, ∃ i : J.{0}, z ∈ range (LawSpec.plus (stage i.down)).hom
      rintro (z|z)
      · obtain ⟨k,h⟩ := Coordinate.boundedCompact {z} isCompact_singleton
        obtain ⟨a,rfl⟩ := h (mem_singleton z)
        exact ⟨⟨k⟩,.inl a,rfl⟩
      · exact ⟨⟨0⟩,.inr z,rfl⟩
    · intro s hs
      apply isClosed_sum_iff.mpr
      refine ⟨(CWStructure.weak_topology _).mpr ?_,Set.toFinite _ |>.isClosed⟩
      intro n j
      obtain ⟨k,f,eq⟩ := stageFactor (characteristic P n j)
      rw [← eq]
      exact (isClosed_sum_iff.mp (hs ⟨k⟩)).1.preimage f.continuous
  obtain ⟨x,hx⟩ := Telescope.factor tel (fun k => v k.down) (by
    intro k
    change _ = L.map (D.map (step k)) ≫ _
    rw [hm]
    exact (hv k.down).symm)
  refine ⟨x,fun n => hx ⟨n⟩,?_⟩
  intro y hy
  apply sub_eq_zero.mp
  apply Coordinate.detect tel Z 1
  · intro k a
    haveI := oddK k.down
    have ss := (E 1 _ (finiteStage k.down).1 (cg k.down)).symm.injective.subsingleton
    exact ⟨0,ss.elim _ _⟩
  · intro k
    rw [Preadditive.comp_sub,hx]
    exact sub_eq_zero.mpr (hy k.down)

lemma infinite {t b p s} (hc : Extension t b c p s) (nat : Natural E p) :
    Infinite E c T d := by
  obtain ⟨S,_⟩ := LineSpaces.complexCells
  letI : CWStructure P := S.cw
  let g := (Incidence.plusObj P).1
  let v n := coordinate E c T d (finiteStage n).1 (cg n) (stage n)
  have hv : ∀ n, L.map (fm (cg n) (cg (n+1)) (LawSpec.plus (inc n))) ≫ v (n+1) = v n := by
    intro n
    exact coord_pull E c T d hc nat _ _ _ _ (inc n) (stage (n+1))
  obtain ⟨x,hx,uniq⟩ := extendStages E g v hv
  refine ⟨forgetK0,nice,fun X _ _ _ => (plusIso X).choose_spec,g,
    fun n => (finiteStage n).1,x,?_,?_⟩
  · intro X _ _ _ hx' h f
    obtain ⟨n,k,rfl⟩ := stageFactor f
    rw [← free_comp h (cg n) g k (stage n),Functor.map_comp,Category.assoc,hx]
    exact coord_pull E c T d hc nat _ _ _ _ _ _
  · intro y hy
    exact uniq y fun n => hy _ (finiteStage n).1 (cg n) (stage n)
set_option maxHeartbeats 3000000 in
lemma comparison (hi : Infinite E c T d)
    (existsTensor : ∀ V : ProductSpace 2, ∀ [CWStructure V.X], ∃ m, Tensor T.dual V m) :
    ProductComparison E c times T d := by
  obtain ⟨a,l,r,g,_,x,hx,_⟩ := hi
  refine ⟨a,l,r,g,x,hx,?_⟩
  intro V cw pull test
  obtain ⟨m,hm⟩ := existsTensor V
  let mixed := fun f : C(V.X,P) => pull f - (pull (projection V 0) + pull (projection V 1))
  have valid (f : C(V.X,P)) (hf : Tensor T.dual V f) : test (mixed f) := by
    intro X _ _ _ hx' h k u
    have res (w : C(V.X,P)) :
        L.map (fm h V.cw.1 (LawSpec.plus k)) ≫ pull w =
        E 2 _ hx' h (c _ (l X) 2 0 (by unfold Valid; decide)
          ((a X).symm (orientation T d (w.comp k)))) := by
      unfold pull
      rw [← Category.assoc,← Functor.map_comp,free_comp]
      exact hx X hx' h _
    unfold mixed
    rw [Preadditive.comp_sub,Preadditive.comp_add,res,res,res]
    have he : orientation T d (f.comp k) = u 0 + u 1 + times X (u 0) (u 1) :=
      tensorCalc T d V f hf X k
    rw [he,map_add,map_add,map_add,map_add,map_add,map_add]
    exact add_sub_cancel_left _ _
  have unique (w) (hw : test w) : w = mixed m := by
    apply detectTests E c V
    intro X _ _ _ hx' h k
    exact (hw X hx' h k).trans (valid m hm X hx' h k).symm
  refine ⟨mixed m,valid m hm,unique,?_⟩
  intro f hf
  rw [← unique _ (valid f hf)]
  unfold mixed
  abel

end Stable

lemma positive (T : UniversalLine) (ht : LineClass.Taut T) (hr : T.rank = 1)
    (d : T.dual.rank = 1) : Positive T d := by
  obtain ⟨_,⟨cw⟩,a,c,hc,laws,g,hg,_,_,all⟩ := LineClasses.classification
  obtain ⟨_,_,_,_,_,ev⟩ := all T ht hr
  letI := cw
  obtain ⟨f,hf⟩ := betaPull T ht hr d
  refine ⟨⟨a,c,hc,laws,g,hg,cw,ev.1⟩,compact 1,hausdorff 1,compact 0,hausdorff 0,
    inc 0,pb (inc 0),fun _ => rfl,pb_of _,?_,f,pb f,pb_of _,hf⟩
  intro y
  change rho 0 y = 0 ↔ _
  constructor
  · intro hy
    obtain ⟨z,rfl⟩ := ((layerExact 0).2 y).mp hy
    obtain ⟨n,hn⟩ := firstPrimitive T ht hr d z
    have eq : layerMap 0 (liftPower T d 0) = u T d 1 := by
      let := ProjectiveK.ringCP 1
      have e : layerMap 0 (liftPower T d 0) = u T d 1 ^ (1 : ℕ) :=
        (topLift T d 0).exists.choose_spec
      exact e.trans (pow_one _)
    change n • liftPower T d 0 = z at hn
    have he : n • u T d 1 = layerMap 0 z := by rw [← eq,← map_zsmul,hn]
    refine ⟨n,he,?_⟩
    intro k hk
    have h := congrArg (pb f) (hk.trans he.symm)
    rw [map_zsmul,map_zsmul,hf] at h
    exact ConnectiveK.beta_bijective.1 (Subtype.ext h)
  · rintro ⟨n,rfl,_⟩
    rw [map_zsmul,rho_u,pointClass,smul_zero]

@[instance_reducible] def ringK (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    CommRing (K0 Y) where
  __ := BundleKSpec.groupStructure
  mul a b := times Y a b
  one := line Y
  mul_assoc := tensorRing.assoc
  mul_comm := tensorRing.comm
  one_mul := tensorRing.unit
  mul_one a := (tensorRing.comm a _).trans (tensorRing.unit a)
  zero_mul a := by change times Y 0 a = 0; rw [map_zero]; rfl
  mul_zero a := map_zero (times Y a)
  left_distrib a := map_add (times Y a)
  right_distrib a b c := by change times Y (a+b) c = _; rw [map_add]; rfl

lemma distributeBott {R : Type*} [CommRing R] (x y b c : R) (h : b*c = 1) :
    c * (x + y + x*y) = c*x + c*y + b*(c*x*(c*y)) := by
  rw [← mul_assoc b,← mul_assoc b,h,one_mul]
  ring

lemma generalPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R) (a b : S) :
    MvPolynomial.eval₂Hom f ![a,b] (MvPolynomial.X 0 + MvPolynomial.X 1 +
      MvPolynomial.C z * (MvPolynomial.X 0 * MvPolynomial.X 1)) = a + b + f z * (a*b) := by
  simp only [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_add,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,MvPolynomial.eval₂_X]
  rfl

lemma evalPoly {S : Type*} [CommRing S] (f : LawSpec.B →+* S) (a b : S) :
    MvPolynomial.eval₂Hom f ![a,b] kuPolynomial = a + b + f beta * (a*b) :=
  generalPoly f beta a b

lemma genericEval {R S : Type*} [CommRing R] [CommRing S]
    (φ : LawSpec.B →+* S) (i : R →+* S) (b c : S) (h : b*c = 1) (hb : φ beta = b) (x y : R) :
    c * i (x + y + x*y) = MvPolynomial.eval₂Hom φ ![c*i x,c*i y] kuPolynomial := by
  rw [map_add,map_add,map_mul,evalPoly,hb]
  exact distributeBott _ _ _ _ h

lemma laurentMap {R : Type*} [CommRing R] (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R) (LaurentPolynomial.T n) =
      LaurentPolynomial.T n := by
  unfold LaurentPolynomial.T
  rw [AddMonoidAlgebra.mapRingHom_single,map_one]

lemma invT {R : Type*} [CommRing R] :
    (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 1 := by
  rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
lemma laurentEval {R : Type*} [CommRing R] (x y : R) :
    let φ : LawSpec.B →+* LaurentPolynomial R := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R)
    let u := fun a => LaurentPolynomial.T (-1) * LaurentPolynomial.C (a : R)
    φ beta = LaurentPolynomial.T 1 ∧ φ inverse = LaurentPolynomial.T (-1) ∧
    u (x + y + x*y) = MvPolynomial.eval₂Hom φ ![u x,u y] kuPolynomial := by
  intro φ u
  exact ⟨laurentMap _,laurentMap _,genericEval φ LaurentPolynomial.C _ _ invT (laurentMap _) x y⟩

lemma evaluation (T : UniversalLine) (d : T.dual.rank = 1) : Evaluation times T d := by
  refine ⟨by simp [kuPolynomial,mult],?_⟩
  intro V m hm Y _ _ _ k
  letI := ringK Y
  refine ⟨ringK Y,fun _ _ => rfl,rfl,fun _ _ => rfl,?_⟩
  let x := fun i => orientation T d ((projection V i).comp k)
  let v := fun i => LaurentPolynomial.T (-1) * LaurentPolynomial.C (x i)
  have ev : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  have eq : orientation T d (m.comp k) = x 0 + x 1 + x 0 * x 1 :=
    tensorCalc T d V m hm Y k
  have h := laurentEval (x 0) (x 1)
  refine ⟨h.1,h.2.1,?_⟩
  dsimp only
  rw [eq]
  exact h.2.2.trans (congrArg (fun w => MvPolynomial.eval₂Hom
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (K0 Y))) w kuPolynomial) ev.symm)

open BottSpec (S2)
open BottProductSpec (wedge)
open GluingSpec (collapse)
set_option maxHeartbeats 2500000 in
lemma squareUnit {b c p s} (ext : Extension times b c p s)
    (T : UniversalLine) (d : T.dual.rank = 1) : SquareUnit c p s T d := by
  let l := nice Unit
  let j := ext.susp S0 l
  let k := ext.susp _ j
  let o := nice S2
  let := l.1
  let := l.2
  let : CompactSpace (suspended 2 S0) := k.1
  let : T2Space (suspended 2 S0) := k.2
  let := o.1
  let := o.2
  obtain ⟨a,_,ha,hb⟩ := ext.bott S0
  let P := wedge S0.point
  let q := collapse P.sub P.closed
  let i : C(S2,S0 × S2) := ⟨fun z => (Sum.inl (),z),continuous_const.prodMk continuous_id⟩
  let w : C(S2,suspended 2 S0) := ⟨fun z => a.symm (q (i z)),
    a.symm.continuous.comp (q.continuous.comp i.continuous)⟩
  refine ⟨l,j,k,o,forgetK0 Unit,forgetK0 S2,(plusIso Unit).choose_spec,
    (plusIso S2).choose_spec,w,fun r t => a.symm_apply_eq.mpr (ha r t _).symm,?_⟩
  intro _ _ f r hr hf
  have er := (BundleGroup.pull f).unique hr (pb_of _)
  subst r
  let z := (forgetK0 Unit).symm (line Unit)
  let A : C(suspended 2 S0,Products.space P) := ⟨a,a.continuous⟩
  obtain ⟨v,hv,hq⟩ := hb (pb A) (pb _) (pb _) (pb q)
    (pb_of _) (pb_of _) (pb_of _) (pb_of _) z
  have hw : pb w (b S0 l 0 z).val = BottSpec.beta := by
    erw [hv,pb_comp,show A.comp w = q.comp i from ContinuousMap.ext fun x => a.apply_symm_apply _,
      ← pb_comp,hq,(tensorRing.natural i _ (pb_of _)).2,pb_comp,pb_comp]
    let inc : C(Unit,S0) := ⟨Sum.inl,continuous_inl⟩
    have hz : pb inc z.val = line Unit :=
      (incl_eq z).symm.trans ((forgetK0 Unit).apply_symm_apply _)
    let g : C(S2,Unit) := ContinuousMap.const _ ()
    change times S2 (pb (inc.comp g) z.val) (pb (ContinuousMap.id S2) _) = _
    erw [← pb_comp,hz,(tensorRing.natural g _ (pb_of _)).1,pb_id,tensorRing.unit]
  have sh : s 1 _ j (s 0 _ l (c _ l 0 0 (by unfold Valid; decide) z)) =
      c _ k 2 0 (by unfold Valid; decide) (b S0 l 0 z) := by
    erw [← ext.transition S0 l 0 0 _ (by unfold Valid; decide),
      ext.shift 0 _ l j 1 _ (by unfold Valid; decide),
      ext.shift 1 _ j k 0 _ (by unfold Valid; decide)]
    rfl
  obtain ⟨m,⟨n,hn,hm⟩,eq⟩ := ext.pull 2 o k (extend w) 0 (by unfold Valid; decide)
  erw [sh,eq]
  apply congrArg (c _ o 2 0 (by unfold Valid; decide))
  apply (forgetK0 S2).injective
  erw [AddEquiv.apply_symm_apply,← orientation_pull,show orientation T d (stage 1) = u T d 1 from rfl,hf]
  change BundleKSpec.Group ℂ (suspended 2 S0) →+ BundleKSpec.Group ℂ (pointed S2) at n
  have en : n = pb (extend w).hom := (BundleGroup.pull (extend w).hom).unique hn (pb_of (extend w).hom)
  erw [incl_eq,hm,en,pb_comp]
  exact hw

namespace Bottom
open Projective FamilyLoops FamilyLoops.DualLine
open BottSpec (S2 disk boundary z)
open scoped OnePoint
set_option maxHeartbeats 2600000
set_option backward.defeqAttrib.useBackward true

def chart := projSphere.trans (complexEquiv 1)
def f : C(S2,CPn 1) := ⟨chart, chart.continuous⟩
def base := (stage 1).comp f
def vector (p : S2) : Fin 2 → ℂ := p.elim ![1,0] (fun t => ![t,1])

lemma span (p : S2) : (base p).space = Submodule.span ℂ {pad (n := 1) (vector p)} := by
  cases p using OnePoint.rec with
  | coe t =>
    let a := P202.ComplexProjective.coordinateVector 1 1 (fun _ => t) 1
    have ha : a ≠ 0 := P202.ComplexProjective.coordinateVector_nonzero _ _ le_rfl _
    change (Projective.line (n := 1) ⟨a,ha⟩).space = _
    rw [line_span]
    have eq : a = vector ↑t := by funext i; fin_cases i <;> rfl
    exact congrArg (fun v => Submodule.span ℂ {pad (n := 1) v}) eq
  | infty =>
    have h : vector ∞ ≠ 0 := fun he => one_ne_zero (congrFun he 0 : (1:ℂ) = 0)
    let a := P202.ComplexProjective.inclusionVector 1 0 (by decide)
      (P202.ComplexProjective.coordinateVector 0 0 0 1)
    have eq : a = vector ∞ := by funext i; fin_cases i <;> rfl
    change (Projective.line (n := 1) ⟨a,eq.symm ▸ h⟩).space = _
    rw [line_span]
    exact congrArg (fun v => Submodule.span ℂ {pad (n := 1) v}) eq

variable (T : UniversalLine) (u : LineEuler.InSpan T (fun p => p.space))
def index (i : Bool) : Fin 2 := if i then 0 else 1
def sectionAt (i : Bool) (p : S2) : T.dual.E (base p) :=
  LinearMap.toContinuousLinearMap (((LinearMap.proj (index i).val).comp
    (base p).space.subtype).comp (u.lin (base p)).toLinearMap)

lemma section_cont {Y : Type} [TopologicalSpace Y] (i : Bool) (p : Y → S2) (hp : Continuous p)
    (a : Y → ℂ) (ha : Continuous a) :
    Continuous (fun y => (⟨base (p y),a y • sectionAt T u i (p y)⟩ : T.dual.Total)) := by
  have h := base.continuous.comp hp
  apply LineClass.continuousHom T (JointTopology.VBundle.scalar ℂ _) _ h
    (fun y => a y • sectionAt T u i (p y))
  intro y v hv
  have hc := ha.continuousAt.mul ((u.cont (index i).val).continuousAt.comp hv)
  exact (Bundle.Trivial.homeomorphProd P ℂ).symm.continuous.continuousAt.comp
    (h.continuousAt.prodMk_nhds hc)

lemma nonzero (i : Bool) (p : disk i) : sectionAt T u i p.val ≠ 0 := by
  have h : vector p.val (index i) ≠ 0 := by
    rcases p with ⟨p,hp⟩
    cases p using OnePoint.rec with
    | infty =>
      cases i
      · exact (hp.1 rfl).elim
      · exact one_ne_zero
    | coe t =>
      cases i
      · exact one_ne_zero
      · change t ≠ 0
        rintro rfl
        exact Clutch.diskDomain true _ hp rfl
  let v : (base p.val).space := ⟨pad (n := 1) (vector p.val),by
    rw [span]; exact Submodule.subset_span rfl⟩
  obtain ⟨w,hw⟩ := (u.lin (base p.val)).surjective v
  intro he
  have hz := congrArg (fun l : T.E (base p.val) →L[ℂ] ℂ => l w) he
  change (u.lin (base p.val) w).val (index i).val = 0 at hz
  rw [hw] at hz
  exact h (by simpa only [v,pad,dif_pos (index i).isLt] using hz)

lemma transition (w : Circle) : sectionAt T u true ↑(z w) =
    z w • sectionAt T u false ↑(z w) := by
  apply ContinuousLinearMap.ext
  intro v
  let a := u.lin (base ↑(z w)) v
  have h := a.property
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp ((show (base ↑(z w)).space ≤ Submodule.span ℂ {pad (n := 1) (vector ↑(z w))} from (span _).le) h)
  change a.val 0 = z w * a.val 1
  rw [← hk]
  change k * z w = z w * (k * 1)
  ring

variable (d : T.dual.rank = 1)
def frame (i : Bool) (p : disk i) : (Fin 1 → ℂ) ≃ₗ[ℂ] T.dual.E (base p.val) :=
  LinearEquiv.ofInjectiveOfFinrankEq
    ((LinearMap.toSpanSingleton ℂ _ (sectionAt T u i p.val)).comp (LinearMap.proj 0))
    (by
      intro a b e
      have h : a 0 = b 0 := smul_left_injective ℂ (nonzero T u i p) e
      funext j
      fin_cases j
      exact h)
    (by rw [VectorBundle.finrank_eq ℂ T.dual.F T.dual.E]
        exact (show Module.finrank ℂ (Fin 1 → ℂ) = 1 by simp).trans d.symm)

def localEquiv (i : Bool) (p : disk i) :
    BottSpec.H.dual.Fiber p.val ≃ₗ[ℂ] T.dual.E (base p.val) :=
  (frameAt i p).symm.trans (frame T u d i p)

lemma agree (p : S2) (h : p ∈ disk false) (k : p ∈ disk true) :
    localEquiv T u d false ⟨p,h⟩ = localEquiv T u d true ⟨p,k⟩ := by
  obtain ⟨w,rfl⟩ := onSeam p h k
  apply LinearEquiv.ext
  intro x
  obtain ⟨v,rfl⟩ := (frameAt true (boundary true w)).surjective x
  change frame T u d false (boundary false w)
      ((frameAt false (boundary false w)).symm (frameAt true (boundary true w) v)) =
    frame T u d true (boundary true w)
      ((frameAt true (boundary true w)).symm (frameAt true (boundary true w) v))
  rw [LinearEquiv.symm_apply_apply,frameRelation,LinearEquiv.symm_apply_apply]
  change (z w * v 0) • sectionAt T u false ↑(z w) = v 0 • sectionAt T u true ↑(z w)
  rw [transition,mul_comm,mul_smul]

lemma betaEq (T : UniversalLine) (ht : LineClass.Taut T) (d : T.dual.rank = 1) :
    orientation T d base = BottSpec.beta := by
  obtain ⟨u⟩ := LineEuler.spanRepresentation FrameEquivalence.frameEquivalence
    Grass.Charts.union_columns T ht
  have localChoice (p : S2) : ∃ e : BottSpec.H.dual.Fiber p ≃ₗ[ℂ] T.dual.E (base p),
      ∀ i (h : p ∈ disk i), e = localEquiv T u d i ⟨p,h⟩ := by
    rcases diskCover p with h|h
    · refine ⟨localEquiv T u d false ⟨p,h⟩,?_⟩
      rintro (_|_) k
      · rfl
      · exact agree T u d _ h k
    · refine ⟨localEquiv T u d true ⟨p,h⟩,?_⟩
      rintro (_|_) k
      · exact (agree T u d _ k h).symm
      · rfl
  choose e he using localChoice
  unfold orientation BottSpec.beta
  apply congrArg (· - Products.line S2)
  symm
  apply value_of_continuous (E := BottSpec.H.dual) (V := (plane T.dual d).pullback base) e
  intro Y _ p hp v hv
  erw [pulled _ base p hp,planeGood T.dual d _ (base.continuous.comp hp)]
  apply (byDisks p hp _).mpr
  intro i
  let D := {t // p t ∈ disk i}
  let q : D → disk i := fun t => ⟨p t.val,t.property⟩
  have hq : Continuous q := (hp.comp continuous_subtype_val).subtype_mk _
  let a : D → Fin 1 → ℂ := fun t => (frameAt i (q t)).symm (v t.val)
  have ha : Continuous a := by
    apply (frameGood i q hq a).mpr
    simp only [a,LinearEquiv.apply_symm_apply]
    exact Continuous.comp (show Continuous (fun y => BottSpec.H.dual.point (p y) (v y)) from hv)
      continuous_subtype_val
  apply (section_cont T u i (fun t : D => p t.val) (hp.comp continuous_subtype_val)
    (fun t => a t 0) ((continuous_apply _).comp ha)).congr
  intro t
  rw [he (p t.val) i t.property]
  rfl

open Cohomology P202.WedgeHomology
open scoped unitInterval
lemma moveCells {X Y : BasedSpace.{0}} (c : Spaces.basedCells X)
    (e : X ≃ₜ Y) (he : e X.point = Y.point) : Nonempty (Spaces.basedCells Y) := by
  let := c.val
  let Z : P202Specs.WedgeHomology.BasedSpace := ⟨X.space,X.point⟩
  let A := vertexSubcomplex Z c.property
  have ha : A.carrier = {X.point} := vertexSubcomplex_carrier Z c.property
  refine PeriodicK.quotientCells A ⟨X.point,ha.ge rfl⟩ Y e ⟨e.isQuotientMap,?_⟩ he
  intro x y
  rw [ha]
  exact e.injective.eq_iff.trans ⟨Or.inl,fun t => t.elim id (fun s => s.1.trans s.2.symm)⟩

lemma zeroCW : IsObject S0 := by
  let e : (PUnit : Type) ≃ₜ Unit := ⟨Equiv.ofUnique _ _,continuous_const,continuous_const⟩
  exact Incidence.objectOfCells (moveCells (Y := S0) Incidence.pointObj.2.some
    (Homeomorph.sumCongr e (Homeomorph.refl _)) rfl).some

abbrev projective := based P (base ∞)
lemma projectiveCW : IsObject projective := by
  obtain ⟨S,_⟩ := LineSpaces.complexCells
  letI := S.cw
  obtain ⟨n,c,hc⟩ := Set.mem_iUnion₂.mp (show base ∞ ∈
    ⋃ n, ⋃ c : Cell P n, openCell P n c by rw [S.cw.cover]; trivial)
  rw [S.strata] at hc
  have h := hc 1
  have ef : (base ∞).space = Grass.Schubert.flag ℂ 1 :=
    (span ∞).trans FinitePowers.flag_one.symm
  rw [inf_eq_left.mpr ef.le,Grass.Schubert.plane_rank] at h
  have ht : S.label ⟨n,c⟩ 0 < 1 := by
    by_contra hh
    rw [Finset.filter_eq_empty_iff.mpr (by intro j _; fin_cases j; exact hh),Finset.card_empty] at h
    contradiction
  have hn := S.dimension n c
  simp [Grass.Schubert.dim,Fin.sum_univ_one,show S.label ⟨n,c⟩ 0 = 0 by omega] at hn
  subst n
  apply Incidence.objectOfCells
  exact ⟨S.cw,c,by erw [S.strata]; exact hc⟩

def forget (X : BasedSpace.{0}) : BasedMap (pointed X) X := extend (ContinuousMap.id X)
def mark (X : BasedSpace.{0}) := LawSpec.plus (ContinuousMap.const Unit X.point)

lemma cone (X : BasedSpace.{0}) (h : IsObject X) (g : IsObject (pointed X)) :
    ∃ D : ConeModel (A := ⟨_,zeroCW⟩) (X := ⟨_,g⟩) (mark X) ⟨_,h⟩,
      D.fromCone.comp (coneInclusion (mark X)) = forget X := by
  let i := mark X
  let q := forget X
  have quot : Topology.IsQuotientMap q := by
    exact Topology.IsQuotientMap.of_inverse (show Continuous (Sum.inl : X → pointed X) from continuous_inl) q.hom.continuous (fun _ => rfl)
  have ker : ∀ a b, q a = q b → a = b ∨ a ∈ Set.range i ∧ b ∈ Set.range i := by
    rintro (x|⟨⟩) (y|⟨⟩) he
    · exact .inl (congrArg Sum.inl he)
    · exact .inr ⟨⟨.inl (),congrArg Sum.inl he.symm⟩,⟨.inr .unit,rfl⟩⟩
    · exact .inr ⟨⟨.inr .unit,rfl⟩,⟨.inl (),congrArg Sum.inl he⟩⟩
    · exact .inl rfl
  obtain ⟨c⟩ := h.2
  let := c.val
  let Z : P202Specs.WedgeHomology.BasedSpace := ⟨X.space,X.point⟩
  let A := vertexSubcomplex Z c.property
  have ha : A.carrier = {X.point} := vertexSubcomplex_carrier Z c.property
  let F : C(X,mappingCone i) := ⟨fun x => coneInclusion i (.inl x),
    (coneInclusion i).hom.continuous.comp continuous_inl⟩
  let G := ContinuousMap.const (↥A) (mappingCone i).point
  let H : (F.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion A)).Homotopy G := {
    toFun := fun z => coneCylinder i (z.1,.inl ())
    continuous_toFun := (coneCylinder i).continuous.comp (continuous_fst.prodMk continuous_const)
    map_zero_left := fun x => (coneCylinder_zero i (.inl ())).trans
      (congrArg F (show x.val = X.point from ha.le x.property).symm)
    map_one_left := fun _ => coneCylinder_one i _ }
  obtain ⟨_,L,hL⟩ := P202.Topology.cwHomotopyExtensionSelf X _ A F G H
  let K : C(I × pointed X,mappingCone i) :=
    ⟨fun z => Sum.elim (fun x => L (z.1,x)) (fun _ => (mappingCone i).point) z.2,by
      have hc := (L.continuous.sumElim (show Continuous (fun _ : I × (PUnit : Type) => (mappingCone i).point) from continuous_const)).comp (Homeomorph.prodSumDistrib (X := I) (Y := ↥X) (Z := (PUnit : Type))).continuous
      apply hc.congr
      rintro ⟨s,x|x⟩ <;> rfl⟩
  obtain ⟨D,hd,_⟩ := Incidence.quotientCone (A := ⟨_,zeroCW⟩) (X := ⟨_,g⟩)
    (Y := ⟨_,h⟩) i q quot ker (by rintro (x|x) <;> rfl) K
    (by rintro (x|⟨⟩); exact L.apply_zero x; rfl)
    (by
      rintro t (⟨⟩|⟨⟩)
      · exact hL t ⟨X.point,ha.ge rfl⟩
      · exact (coneCylinder_point i t).symm)
  exact ⟨D,BasedMap.ext hd⟩

abbrev sphere := suspended 2 S0
lemma sphereCW : IsObject sphere :=
  Incidence.suspObj (Susp ⟨_,zeroCW⟩ (Incidence.suspObj _))

lemma squareHomeo (w : C(S2,sphere))
    (hw : ∀ r t : I, w (ConnectiveSpec.square r t) = suspMk _ r (suspMk S0 t (Sum.inl ()))) :
    IsHomeomorph w ∧ w ∞ = sphere.point := by
  let := niceZero.1
  let := niceZero.2
  let := (niceN niceZero 2).2
  let P := wedge S0.point
  let q := GluingSpec.collapse P.sub P.closed
  let i : S2 → S0 × S2 := fun z => (Sum.inl (),z)
  obtain ⟨a,hp,ha⟩ := doubleIso S0
  have e (z : S2) : a (w z) = q (i z) := by
    obtain ⟨v,rfl⟩ := ConnectiveK.sphereTwo_surj z
    change a (w (ConnectiveSpec.square (v 0) (v 1))) = _
    rw [hw,ha]
    rfl
  have po : w ∞ = sphere.point :=
    a.injective ((e ∞).trans (((spaceModel P).base (i ∞) (.inr rfl)).trans hp.symm))
  refine ⟨isHomeomorph_iff_continuous_bijective.mpr ⟨w.continuous,?_,?_⟩,po⟩
  · intro x y h
    have eq := (e x).symm.trans ((congrArg a h).trans (e y))
    have hit {x y} (he : q (i x) = q (i y)) (hx : x ≠ ∞) : x = y :=
      congrArg Prod.snd (ConnectiveK.collapse_faithful P _ _ he
        (by rintro (h|h); cases h; exact hx h))
    by_cases hx : x = ∞
    · by_cases hy : y = ∞
      · exact hx.trans hy.symm
      exact (hit eq.symm hy).symm
    exact hit eq hx
  · intro y
    rcases cover P (a y) with he|⟨⟨x,z⟩,hx,he⟩
    · exact ⟨∞,po.trans (a.injective (hp.trans he.symm))⟩
    rcases x with ⟨⟩|⟨⟩
    · exact ⟨z,a.injective ((e z).trans he)⟩
    · exact (hx (.inl rfl)).elim

lemma testSphere [Preadditive CentralSpec.Periodic.Cat] : FiniteBased (pointed S2) ∧ IsCGWH (pointed S2) := by
  have cc := moveCells (X := pointed (CPn 1)) (Y := pointed S2) (finiteStage 1).1.2.some
    (Homeomorph.sumCongr chart.symm (Homeomorph.refl _)) rfl
  exact ⟨⟨(nice _).1,cc⟩,(Incidence.objectOfCells cc.some).1⟩

lemma finSphere : FiniteBased sphere := ⟨(niceN niceZero 2).1,sphereCW.2⟩

variable {Z : OrthogonalSpec.Seq.{0}} [Preadditive CentralSpec.Periodic.Cat]
    (E : IsoFamily Z) {b : Raise} {c : PeriodicTheory.Chart} {p : Pulls} {s : PeriodicTheory.Shift}

lemma injectTest (ext : Extension times b c p s) (nat : Natural E p)
    (w : C(S2,sphere)) (hw : IsHomeomorph w)
    (x y : PeriodicSpec.Maps Z sphere sphereCW.1 2)
    (eq : L.map (fm testSphere.2 sphereCW.1 (extend w)) ≫ x =
      L.map (fm testSphere.2 sphereCW.1 (extend w)) ≫ y) : x = y := by
  let o := nice S2
  let k : Nice sphere := niceN niceZero 2
  let := o.1
  let := o.2
  let := k.1
  let := k.2
  let A := c sphere k 2 0 (by unfold Valid; decide)
  let R := E 2 sphere finSphere sphereCW.1
  obtain ⟨x,rfl⟩ := (A.trans R).surjective x
  obtain ⟨y,rfl⟩ := (A.trans R).surjective y
  have q := nat 2 testSphere.1 finSphere testSphere.2 sphereCW.1 o k (extend w)
  have e : p 2 o k (extend w) (A x) = p 2 o k (extend w) (A y) :=
    (E 2 _ testSphere.1 testSphere.2).injective ((q _).trans (eq.trans (q _).symm))
  obtain ⟨r,hr,h⟩ := ext.pull 2 o k (extend w) 0 (by unfold Valid; decide)
  have er : r = rp o k (extend w) := rp_unique _ _ _ hr
  have e' := (c _ o 2 0 (by unfold Valid; decide)).injective
    ((h x).symm.trans (e.trans (h y)))
  rw [er] at e'
  have e'' : pb (extend w).hom x.val = pb (extend w).hom y.val := congrArg Subtype.val e'
  let i : C(S2,pointed S2) := ⟨Sum.inl,continuous_inl⟩
  have ew := congrArg (pb i) e''
  rw [pb_comp,pb_comp] at ew
  change pb w x.val = pb w y.val at ew
  let a : C(sphere,S2) := ⟨hw.homeomorph.symm,hw.homeomorph.symm.continuous⟩
  have ex := congrArg (pb a) ew
  rw [pb_comp,pb_comp,show w.comp a = ContinuousMap.id _ from
    ContinuousMap.ext hw.homeomorph.apply_symm_apply,pb_id,pb_id] at ex
  exact congrArg (A.trans R) (Subtype.ext ex)

lemma restrictUnique {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (a b : RelativeSequence.R (pointed X) ≃+ K0 X) (ha : restricts X a) (hb : restricts X b) :
    a = b := by
  let := (nice X).1
  let := (nice X).2
  obtain ⟨r,hr,er⟩ := ha
  obtain ⟨t,ht,et⟩ := hb
  have eq := (BundleGroup.pull (⟨Sum.inl,continuous_inl⟩ : C(X,pointed X))).unique hr ht
  exact AddEquiv.ext fun v => (er v).trans ((DFunLike.congr_fun eq v.val).trans (et v).symm)

lemma descend (g : IsCGWH (pointed P)) (x : PeriodicSpec.Maps Z (pointed P) g 2)
    (hz : L.map (fm zeroCW.1 g (mark projective)) ≫ x = 0) :
    ∃ y : PeriodicSpec.Maps Z projective projectiveCW.1 2,
      L.map (fm g projectiveCW.1 (forget projective)) ≫ y = x := by
  let := projectiveCW.2.some.val
  have hp : IsObject (pointed projective) := Incidence.plusObj projective
  obtain ⟨D,hD⟩ := cone projective projectiveCW hp
  have eq := (Exactness.coneOut (A := ⟨_,zeroCW⟩) (X := ⟨_,hp⟩) (C := ⟨_,projectiveCW⟩)
    (mark projective) D (Incidence.suspObj _)).1
  rw [hD] at eq
  exact (eq _ x).mp hz

lemma compose {X Y W : BasedSpace.{0}} (h : IsCGWH X) (k : IsCGWH Y) (l : IsCGWH W)
    (a : BasedMap X Y) (b : BasedMap Y W) :
    L.map (fm h k a) ≫ L.map (fm k l b) = L.map (fm h l (b.comp a)) :=
  (Exactness.fmapComp (A := ⟨X,h⟩) (X := ⟨Y,k⟩) (Y := ⟨W,l⟩) a b).symm

set_option maxHeartbeats 4000000 in
lemma normalized (ext : Extension times b c p s) (nat : Natural E p)
    (T : UniversalLine) (ht : LineClass.Taut T) (d : T.dual.rank = 1) :
    ReducedOrientation E c s T d := by
  obtain ⟨a,l,r,g,_,x,hx,_⟩ := infinite E c T d ext nat
  have hz : L.map (fm zeroCW.1 g (mark projective)) ≫ x = 0 := by
    have eq : orientation T d (ContinuousMap.const Unit (base ∞)) = 0 :=
      (orientation_pull T d (ContinuousMap.const Unit (f ∞)) (stage 1)).symm.trans
        (pointPull T d 1 (f ∞))
    have h := hx Unit ⟨niceZero.1,zeroCW.2⟩ zeroCW.1 (ContinuousMap.const Unit (base ∞))
    rw [eq,map_zero,map_zero,map_zero] at h
    exact h
  obtain ⟨y,hy⟩ := descend g x hz
  obtain ⟨l₀,l₁,l₂,o,a₀,a₂,ha₀,ha₂,w,hw,unit⟩ := squareUnit ext T d
  obtain ⟨wh,wp⟩ := squareHomeo w hw
  let W := wh.homeomorph
  have hbase := betaEq T ht d
  let j : BasedMap sphere projective := ⟨base.comp ⟨W.symm,W.symm.continuous⟩,by
    change base (W.symm sphere.point) = base ∞
    rw [show W.symm sphere.point = ∞ from W.symm_apply_eq.mpr wp.symm]⟩
  have hj (z) : j (w z) = base z := congrArg base (W.symm_apply_apply z)
  refine ⟨chart,fun z => span ↑z,span ∞,hbase,W,hw,?_⟩
  refine ⟨g,projectiveCW.1,sphereCW.1,finSphere,y,j,a,l,l₁,hj,r,?_,?_⟩
  · intro X _ _ _ h k v
    exact (congrArg (L.map (fm k g (LawSpec.plus v)) ≫ ·) hy).trans (hx X h k v)
  apply injectTest E ext nat w wh
  have hf : pb f (u T d 1) = BottSpec.beta :=
    (orientation_pull T d f (stage 1)).trans hbase
  have he := unit f (pb f) (pb_of f) hf
  rw [restrictUnique a₀ (a Unit) ha₀ (r Unit),restrictUnique a₂ (a S2) ha₂ (r S2)] at he
  have hn := nat 2 testSphere.1 finSphere testSphere.2 sphereCW.1 o l₂ (extend w)
    (s 1 _ l₁ (s 0 _ l₀ (c _ l₀ 0 0 (by unfold Valid; decide) ((a Unit).symm (line Unit)))))
  erw [he] at hn
  have comm : j.comp (extend w) = (forget projective).comp (LawSpec.plus base) := by
    ext v
    cases v with
    | inl z => exact hj z
    | inr => exact j.point_eq
  erw [← Category.assoc,compose,comm,← compose testSphere.2 g projectiveCW.1,
    Category.assoc,hy]
  exact (hx S2 testSphere.1 testSphere.2 base).trans hn
end Bottom
theorem kuLaw : ku := by
  obtain ⟨t,b,c,p,s,ht,ext,_,_,_,_,per,comp⟩ := GradedComparison.comparison
  have et := tensor_unique ht
  subst t
  refine ⟨times,b,c,p,s,ht,ext,per,comp,?_⟩
  obtain ⟨h,e,r,w,a,m,_,gr,_,coeff,_,hm,_,add,rest⟩ := comp
  letI := add
  obtain ⟨K,U,cl,D,y,f,g,F,i,W,v,j,E,R,_,_,sgn,laur,_,_,_,_,norm,_boundary,_spectral,_representatives,links,ops,_⟩ := rest
  obtain ⟨_,_,_,_,_,_,_,_,_,_,T,ht,hr,_,d,_,tensor,_⟩ := OrdinaryLaw.specialization

  exact ⟨h,m,coeff,evenChart gr hm,T,ht,hr,d,pointClass T d,
    positive T ht hr d,squareUnit ext T d,
    (fun V _ => ⟨(tensor V).1,tensorCalc T d V⟩),evaluation T d,add,K,U,cl,W,D,v,E,R,sgn,laur,norm,links,
    infinite E c T d ext ops.1,comparison E c T d (infinite E c T d ext ops.1) (fun V _ => (tensor V).1),
    Bottom.normalized E ext ops.1 T ht d,e,r,w,a,gr,ops⟩

theorem result : LawSpec.result :=
  ⟨TensorLaw.tensorLaw, OrdinaryLaw.specialization, kuLaw, calculations⟩
end IndexGeometry.TOP05.Law

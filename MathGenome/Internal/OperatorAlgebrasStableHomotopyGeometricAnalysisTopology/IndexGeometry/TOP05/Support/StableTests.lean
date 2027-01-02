import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LevelModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StableTests
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_7
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_Cellular

open CategoryTheory
namespace IndexGeometry.TOP05.StableTests
open IndexGeometry.TOP05.Sequential LevelSpec OrthogonalSpec StableTestsSpec
universe u v w

private theorem precomp {C : Type*} [Category C] {T : C ⥤ C} (a : 𝟭 C ⟶ T)
    {X Y Z : C} (f : X ⟶ Y) [IsIso (T.map f)] [IsIso (a.app Z)] :
    Function.Bijective (fun g : Y ⟶ Z => f ≫ g) := by
  have nat {A B : C} (g : A ⟶ B) : g ≫ a.app B = a.app A ≫ T.map g :=
    a.naturality g
  constructor
  · intro g h e
    change f ≫ g = f ≫ h at e
    have d := congrArg T.map e
    rw [T.map_comp, T.map_comp, cancel_epi] at d
    rw [← cancel_mono (a.app Z), nat g, nat h, d]
  · intro g
    refine ⟨a.app Y ≫ inv (T.map f) ≫ T.map g ≫ inv (a.app Z), ?_⟩
    change f ≫ _ = g
    rw [← Category.assoc, nat f, Category.assoc, IsIso.hom_inv_id_assoc,
      ← Category.assoc, ← nat g, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem firstIso {C : Type*} [Category C] {A B D E : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E)
    [IsIso (f ≫ g)] [IsIso (g ≫ h)] : IsIso f := by
  have : IsIso g := by
    refine ⟨⟨inv (f ≫ g) ≫ f, ?_, by simp⟩⟩
    rw [← cancel_mono (g ≫ h)]
    rw [Category.assoc, Category.assoc, ← Category.assoc f, IsIso.inv_hom_id_assoc, Category.id_comp]
  exact IsIso.of_isIso_comp_right f g

variable {D : Type (u+1)} [Category.{u} D] (E : Levels D) (U : D ⥤ Seq.{u})

/-- A stable map becomes level invertible after replacement. On mapping
classes into an Ω-spectrum we can undo its unit, giving the forward direction.
Conversely, testing against QX and QY produces a morphism g in the level
localization with f ≫ g and g ≫ Qf equal to the two units. Each stable group
functor factors through this localization, so two-out-of-six applies. -/
theorem detectionOfReplacement
    (levels : ∀ {X Y : D} (f : X ⟶ Y), weak E f ↔ weak seq (U.map f))
    (Q : D ⥤ D) (η : 𝟭 _ ⟶ Q)
    (r : ∀ X, isOmegaSpectrum (U.obj (Q.obj X)) ∧ stableEquivalences (U.map (η.app X))) :
    detection E U := by
  let L := (weak E).Q
  let P := fun j : ℤ => U ⋙ stableGroupFunctor j
  have pw (j : ℤ) : (weak E).IsInvertedBy (P j) := by
    intro X Y f hf
    exact JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
      (U.map f).hom ((levels f).mp hf) j
  have qw {X Y : D} (f : X ⟶ Y) (hf : stableEquivalences (U.map f)) :
      weak E (Q.map f) := by
    apply (levels _).mpr
    apply (omegaStableEquivalence_iff_levelWeakEquivalence (U.map (Q.map f))
      (r X).1 (r Y).1).mp
    intro j
    have : IsIso ((P j).map f) := hf j
    have : IsIso ((P j).map (η.app X)) := (r X).2 j
    have : IsIso ((P j).map (η.app Y)) := (r Y).2 j
    change IsIso ((P j).map (Q.map f))
    rw [← isIso_comp_left_iff ((P j).map (η.app X)), ← Functor.map_comp,
      ← η.naturality, Functor.map_comp]
    change IsIso ((P j).map f ≫ (P j).map (η.app Y))
    infer_instance
  intro X Y f
  constructor
  · intro hf Z hz
    have h : (weak E).IsInvertedBy (Q ⋙ L) := by
      intro A B g hg
      exact (weak E).Q_inverts _ (qw g (fun j => pw j g hg))
    let T := Localization.lift (Q ⋙ L) h L
    let τ : L ⟶ Q ⋙ L := { app A := L.map (η.app A)
                           naturality := by
                             intro A B g
                             change L.map g ≫ L.map (η.app B) = L.map (η.app A) ≫ L.map (Q.map g)
                             rw [← L.map_comp, ← L.map_comp, ← η.naturality]
                             rfl }
    let a := Localization.liftNatTrans L (weak E) L (Q ⋙ L) (𝟭 _) T τ
    have : IsIso (T.map (L.map f)) :=
      (NatIso.isIso_map_iff (Localization.fac _ h L) f).mpr ((weak E).Q_inverts _ (qw f hf))
    have : IsIso (a.app (L.obj Z)) := by
      have hw := (omegaStableEquivalence_iff_levelWeakEquivalence
        (U.map (η.app Z)) hz (r Z).1).mp (r Z).2
      have : IsIso (τ.app Z) := (weak E).Q_inverts _ ((levels _).mpr hw)
      unfold a
      rw [Localization.liftNatTrans_app]
      infer_instance
    exact precomp a (L.map f) (Z := L.obj Z)
  · intro ht j
    obtain ⟨g,hg⟩ := (ht _ (r X).1).2 (L.map (η.app X))
    change L.map f ≫ g = L.map (η.app X) at hg
    have he : g ≫ L.map (Q.map f) = L.map (η.app Y) := by
      apply (ht _ (r Y).1).1
      change L.map f ≫ _ = L.map f ≫ _
      rw [← Category.assoc, hg, ← L.map_comp, ← η.naturality, L.map_comp]
      rfl
    let F := Localization.lift (P j) (pw j) L
    have unit (A : D) : IsIso (F.map (L.map (η.app A))) :=
      (NatIso.isIso_map_iff (Localization.fac _ (pw j) L) _).mpr ((r A).2 j)
    have : IsIso (F.map (L.map f) ≫ F.map g) := by
      rw [← F.map_comp, hg]
      exact unit X
    have : IsIso (F.map g ≫ F.map (L.map (Q.map f))) := by
      rw [← F.map_comp, he]
      exact unit Y
    exact (NatIso.isIso_map_iff (Localization.fac _ (pw j) L) f).mp
      (firstIso (F.map (L.map f)) (F.map g) (F.map (L.map (Q.map f))))

theorem sequential : StableTestsSpec.sequential.{u} := by
  obtain ⟨Q,η,r⟩ := spectrification.{u}
  exact detectionOfReplacement seq (𝟭 _) (fun _ => Iff.rfl) Q η r

theorem orthogonalOfReplacement (h : StableTestsSpec.replacement.{u}) :
    StableTestsSpec.orthogonal.{u} := by
  obtain ⟨Q,η,r⟩ := h
  exact detectionOfReplacement orth restriction (fun _ => Iff.rfl) Q η r

private theorem isoPre {C : Type*} [Category C] {A B : C} (f : A ⟶ B)
    [IsIso f] (Z : C) : Function.Bijective (fun g : B ⟶ Z => f ≫ g) :=
  ⟨fun _ _ h => (cancel_epi f).mp h, fun g => ⟨inv f ≫ g, by simp⟩⟩

/-- A square of level replacements transports the test. In particular the
horizontal arrow can be any lift between cofibrant models. -/
theorem testOnModels {X Y X' Y' : D} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (p : X' ⟶ X) (q : Y' ⟶ Y) (hp : weak E p) (hq : weak E q)
    (sq : p ≫ f = f' ≫ q) :
    test E U f ↔ test E U f' := by
  let L := (weak E).Q
  have : IsIso (L.map p) := (weak E).Q_inverts _ hp
  have : IsIso (L.map q) := (weak E).Q_inverts _ hq
  have e : L.map p ≫ L.map f = L.map f' ≫ L.map q := by
    rw [← L.map_comp, sq, L.map_comp]
  constructor
  · intro h Z hz
    have b := (isoPre (L.map p) (L.obj Z)).comp
      ((h Z hz).comp (isoPre (inv (L.map q)) (L.obj Z)))
    convert b using 1
    funext g
    change L.map f' ≫ g = L.map p ≫ L.map f ≫ inv (L.map q) ≫ g
    rw [← Category.assoc, e, Category.assoc, IsIso.hom_inv_id_assoc]
  · intro h Z hz
    have b := (isoPre (inv (L.map p)) (L.obj Z)).comp
      ((h Z hz).comp (isoPre (L.map q) (L.obj Z)))
    convert b using 1
    funext g
    change L.map f ≫ g = inv (L.map p) ≫ L.map f' ≫ L.map q ≫ g
    rw [← Category.assoc (L.map f'), ← e, Category.assoc, IsIso.inv_hom_id_assoc]

theorem orthogonalOmega {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y)
    (hx : isOmegaSpectrum (restriction.obj X)) (hy : isOmegaSpectrum (restriction.obj Y)) :
    stableEquivalences (restriction.map f) ↔ test orth restriction f := by
  let L := (weak orth).Q
  constructor
  · intro hf Z _
    have : IsIso (L.map f) := (weak orth).Q_inverts f
      ((omegaStableEquivalence_iff_levelWeakEquivalence (restriction.map f) hx hy).mp hf)
    exact isoPre (L.map f) (L.obj Z)
  · intro ht j
    obtain ⟨g,hg⟩ := (ht X hx).2 (𝟙 _)
    change L.map f ≫ g = 𝟙 _ at hg
    have : IsIso (L.map f) := by
      refine ⟨⟨g, hg, ?_⟩⟩
      apply (ht Y hy).1
      change L.map f ≫ g ≫ L.map f = L.map f ≫ 𝟙 _
      rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]
    let P := restriction ⋙ stableGroupFunctor j
    have pw : (weak orth).IsInvertedBy P := by
      intro A B k hk
      exact JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
        (restriction.map k).hom hk j
    exact (NatIso.isIso_map_iff (Localization.fac P pw L) f).mp
      (Functor.map_isIso (Localization.lift P pw L) (L.map f))

end IndexGeometry.TOP05.StableTests

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement
open JointGeometry.CWReplacement.Specs Topology
open scoped OnePoint unitInterval RealInnerProductSpace
namespace IndexGeometry.TOP05.StableTests.Tower
open OrthogonalSpec

variable {a b c : ℕ}

def drop (x : V (a+1)) : V a := WithLp.toLp 2 (fun i => x i.succ)

/-- Extend an isometry by the identity on the new first coordinate.
This is the same coordinate used by OrthogonalSpec.circle. -/
def liftEmb (f : V a →ₗᵢ[ℝ] V b) : V (a+1) →ₗᵢ[ℝ] V (b+1) :=
  LinearMap.isometryOfInner
    { toFun x := WithLp.toLp 2 (Fin.cons (x 0) (f (drop x)).ofLp)
      map_add' := by
        intro x y
        have h : drop (x+y) = drop x + drop y := rfl
        ext i
        cases i using Fin.cases <;> simp [h]
      map_smul' := by
        intro r x
        have h : drop (r • x) = r • drop x := rfl
        ext i
        cases i using Fin.cases <;> simp [h] } (by
      intro x y
      have h := f.inner_map_map (drop x) (drop y)
      rw [PiLp.inner_apply, PiLp.inner_apply] at h
      simp [drop] at h
      simp [PiLp.inner_apply, Fin.sum_univ_succ, h, drop] )

@[simp] lemma lift_zero (f : V a →ₗᵢ[ℝ] V b) (x : V (a+1)) :
    liftEmb f x 0 = x 0 := rfl
@[simp] lemma lift_succ (f : V a →ₗᵢ[ℝ] V b) (x : V (a+1)) (i : Fin b) :
    liftEmb f x i.succ = f (drop x) i := by
  simp [liftEmb, LinearMap.isometryOfInner]

@[simp] lemma inc_zero (x : V a) : inclusion a x 0 = 0 := rfl
@[simp] lemma inc_succ (x : V a) (i : Fin a) : inclusion a x i.succ = x i := by
  simp [OrthogonalSpec.inclusion, LinearMap.isometryOfInner]

@[simp] lemma drop_lift (f : V a →ₗᵢ[ℝ] V b) (x : V (a+1)) :
    drop (liftEmb f x) = f (drop x) := by ext i; exact lift_succ _ _ _
@[simp] lemma drop_inc (x : V a) : drop (inclusion a x) = x := by
  ext i; exact inc_succ _ _

def liftTotal (p : Total a b) : Total (a+1) (b+1) :=
  ⟨liftEmb p.emb, inclusion b p.vec, fun x => by
    have h := p.perp (drop x)
    rw [PiLp.inner_apply] at h
    simpa [PiLp.inner_apply, Fin.sum_univ_succ] using h⟩

def shift : J a b → J (a+1) (b+1)
  | .some p => OnePoint.some (liftTotal p)
  | _ => ∞

lemma total_ext {p q : Total a b} (h : ∀ x, p.emb x = q.emb x) (v : p.vec = q.vec) :
    OnePoint.some p = OnePoint.some q :=
  congrArg OnePoint.some (closed_coords.injective (Prod.ext (funext h) v))

lemma shift_unit (a : ℕ) : shift (unit a) = unit (a+1) := by
  apply total_ext
  · intro x
    change liftEmb LinearIsometry.id x = x
    ext i
    cases i using Fin.cases
    · rfl
    · exact lift_succ _ _ _
  · exact map_zero (inclusion _)

lemma shift_comp (g : J b c) (f : J a b) :
    shift (compose g f) = compose (shift g) (shift f) := by
  cases g using OnePoint.rec <;> cases f using OnePoint.rec <;> try rfl
  rename_i p q
  apply total_ext
  · intro x
    change liftEmb (p.emb.comp q.emb) x = liftEmb p.emb (liftEmb q.emb x)
    ext i
    cases i using Fin.cases <;> simp
  · change inclusion c (p.vec + p.emb q.vec) =
      inclusion c p.vec + liftEmb p.emb (inclusion b q.vec)
    rw [map_add]
    congr 1

lemma shift_circle (j : J a b) (t : I) :
    compose (shift j) (circle a t) = compose (circle b t) j := by
  cases j using OnePoint.rec with
  | infty => simp [shift]
  | coe p =>
    unfold circle
    split
    · apply total_ext
      · intro x
        change liftEmb p.emb (inclusion a x) = inclusion b (p.emb x)
        ext i
        cases i using Fin.cases <;> simp
      · have h (r : ℝ) : liftEmb p.emb (EuclideanSpace.single 0 r) =
            EuclideanSpace.single 0 r := by
          have d : drop (EuclideanSpace.single (0 : Fin (a+1)) r) = 0 := by
            ext i
            simp [drop, EuclideanSpace.single]
          ext i
          cases i using Fin.cases <;> simp [d]
        simp only [liftTotal, standard, h, add_comm]
    · simp

open private extend from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched

lemma shift_continuous : Continuous (shift (a := a) (b := b)) := by
  let F : J a b → J 0 0 → J (a+1) (b+1) := fun j z =>
    match z with
    | .some _ => shift j
    | _ => ∞
  have hc : Continuous (fun p : Total a b × Total 0 0 => liftTotal p.1) := by
    apply continuous_induced_rng.mpr
    refine (continuous_pi fun x => ?_).prodMk
      ((inclusion b).continuous.comp (closed_coords.continuous.snd.comp continuous_fst))
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (b+1) => ℝ)).comp
      (f := fun p : Total a b × Total 0 0 => (liftEmb p.1.emb x).ofLp)
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i =>
      simp only [lift_succ]
      exact (PiLp.continuous_apply 2 (fun _ : Fin b => ℝ) i).comp
        (((continuous_apply (drop x)).comp closed_coords.continuous.fst).comp continuous_fst)
  have e := extend F (fun p : Total a b × Total 0 0 => liftTotal p.1)
    (by intro y; cases y <;> rfl) (fun _ => rfl) (fun _ _ => rfl) hc (by
      intro p
      have h : p.2.vec = 0 := Subsingleton.elim _ _
      simp [liftTotal, h])
  exact e.comp (continuous_id.prodMk (continuous_const (y := unit 0)))

variable (X : OrthogonalSpectrum.{u})
abbrev stages (n k : ℕ) := towerStages (restrict X).obj n k
abbrev step (n k : ℕ) := towerStep (restrict X).obj n k

/-- Orthogonal action at the kth iterated loop stage. -/
def act : (k : ℕ) → {m n : ℕ} → J m n → BasedMap (stages X m k) (stages X n k)
  | 0, m, n, j => ⟨⟨X.val.act j, (X.property.continuous m n).comp
      (continuous_const.prodMk continuous_id)⟩, X.property.based j⟩
  | k+1, _, _, j => loopMap (act k (shift j))

lemma act_eval (k : ℕ) (j : J a b) (x : stages X a (k+1)) (t : I) :
    asPath (act X (k+1) j x) t = act X k (shift j) (asPath x t) := rfl

lemma step_eval (k : ℕ) (x : stages X a (k+1)) (t : I) :
    asPath (step X a (k+1) x) t = step X (a+1) k (asPath x t) := rfl

/-- The telescope step inserts the innermost loop. Its naturality for
arbitrary Thom morphisms follows recursively from the circle square. -/
lemma act_step (j : J a b) (k : ℕ) (x : stages X a k) :
    act X (k+1) j (step X a k x) = step X b k (act X k j x) := by
  induction k generalizing a b with
  | zero =>
    apply loop_ext
    intro t
    change X.val.act (shift j) (X.val.act (circle a t) x) =
      X.val.act (circle b t) (X.val.act j x)
    erw [← X.property.composition, ← X.property.composition, shift_circle]
  | succ k ih =>
    apply loop_ext
    intro t
    rw [act_eval, step_eval, step_eval, act_eval]
    exact ih _ _

lemma act_id (k : ℕ) (x : stages X a k) : act X k (unit a) x = x := by
  induction k generalizing a with
  | zero => exact X.property.identity _ _
  | succ k ih =>
    apply loop_ext
    intro t
    rw [act_eval, shift_unit]
    exact ih _

lemma act_infty (k : ℕ) (x : stages X a k) :
    act X k (∞ : J a b) x = (stages X b k).point := by
  induction k generalizing a b with
  | zero => exact X.property.infinity _ _ _
  | succ k ih => exact loop_ext fun t => ih (b := b+1) (a := a+1) (asPath x t)

lemma act_comp (k : ℕ) (g : J b c) (f : J a b) (x : stages X a k) :
    act X k (compose g f) x = act X k g (act X k f x) := by
  induction k generalizing a b c with
  | zero => exact X.property.composition _ _ _
  | succ k ih =>
    apply loop_ext
    intro t
    rw [act_eval, act_eval, act_eval, shift_comp]
    exact ih _ _ _

lemma act_continuous (k : ℕ) :
    Continuous (fun p : J a b × stages X a k => act X k p.1 p.2) := by
  induction k generalizing a b with
  | zero => exact X.property.continuous _ _
  | succ k ih =>
    let h : C((J a b × stages X a (k+1)) × I, stages X (b+1) k) :=
      ⟨fun p => act X k (shift p.1.1) (asPath p.1.2 p.2),
        (ih (a := a+1) (b := b+1)).comp
          ((shift_continuous.comp (continuous_fst.comp continuous_fst)).prodMk
            ((show Continuous (fun p : Path (stages X (a+1) k).point (stages X (a+1) k).point × I =>
              p.1 p.2) from continuous_eval).comp
                ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
    exact continuous_induced_rng.mpr h.curry.continuous

abbrev tel (n : ℕ) := omegaStage (restrict X).obj n
abbrev raw (n : ℕ) := omegaRawStage (restrict X).obj n
def action (j : J a b) : BasedMap (tel X a) (tel X b) :=
  telescopeMap (fun k => act X k j) (act_step X j)

open private continuous_into_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement_LoopTelescope

lemma action_continuous :
    Continuous (fun p : J a b × tel X a => action X p.1 p.2) := by
  have h : Continuous (fun p : J a b × raw X a =>
      rawTelescopeMap (fun k => act X k p.1) (act_step X p.1) p.2) := by
    apply (isQuotientMap_quot_mk (r := TelescopeRel (stages X a) (step X a))).continuous_lift_prod_right
    let g : (Σ k, (I × stages X a k) × J a b) → raw X b := fun p =>
      rawTelescopeStrip (step X b) p.1 (p.2.1.1, act X p.1 p.2.2 p.2.1.2)
    have hg : Continuous g := by
      apply continuous_sigma
      intro k
      exact (rawTelescopeStrip (step X b) k).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((act_continuous X k).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
    exact (hg.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap
  let : UCompactlyGeneratedSpace.{u} (tel X a) :=
    (ConvenientStages.telescopeStages_isCGWH (restrict X) a).1
  let := LevelModel.compactLeft (J a b) (tel X a)
  let p : C(J a b × tel X a, J a b × raw X a) :=
    (ContinuousMap.id _).prodMap (telescopeToRaw (restrict X).obj a).hom
  exact @continuous_into_kification (J a b × tel X a) (raw X b) _ _ _ _
    (@Continuous.comp (J a b × tel X a) (J a b × raw X a) (raw X b) _ _ _ p _ h p.continuous)

def obj : OrthogonalSpectrum.{u} :=
  ⟨⟨tel X, fun j => action X j⟩,
    { convenient := ConvenientStages.telescopeStages_isCGWH (restrict X)
      continuous := fun _ _ => action_continuous X
      infinity := by
        intro m n x
        refine Quot.inductionOn x ?_
        rintro ⟨k,s,x⟩
        exact (congrArg (telescopeMk (step X n) k s) (act_infty X (b := n) k x)).trans
          (Quot.sound (.ray k s))
      based := fun j => (action X j).point_eq
      identity := by
        intro n x
        refine Quot.inductionOn x ?_
        rintro ⟨k,s,x⟩
        exact congrArg (telescopeMk (step X n) k s) (act_id X k x)
      composition := by
        intro l m n j i x
        refine Quot.inductionOn x ?_
        rintro ⟨k,s,x⟩
        exact congrArg (telescopeMk (step X n) k s) (act_comp X k j i x) }⟩

def arrow : X ⟶ obj X where
  level := (telescopeUnit (restrict X)).level
  natural _ _ := rfl

variable {X} {Y : OrthogonalSpectrum.{u}}

lemma act_natural (f : X ⟶ Y) (k : ℕ) (j : J a b) (x : stages X a k) :
    (loopTowerMap (restriction.map f).hom k).level b (act X k j x) =
      act Y k j ((loopTowerMap (restriction.map f).hom k).level a x) := by
  induction k generalizing a b with
  | zero => exact f.natural j x
  | succ k ih => exact loop_ext fun t => ih (shift j) (asPath x t)

def map (f : X ⟶ Y) : obj X ⟶ obj Y where
  level := (telescopeSpectrumMap (restriction.map f).hom).level
  natural := by
    intro m n j x
    refine Quot.inductionOn x ?_
    rintro ⟨k,s,x⟩
    exact congrArg (telescopeMk (step Y n) k s) (act_natural f k j x)

/-- The orthogonal telescope. Its levels and maps on levels are those
of sequential spectrification. The structure maps are compared below. -/
def Q : OrthogonalSpectrum.{u} ⥤ OrthogonalSpectrum.{u} where
  obj := obj
  map := map
  map_id A := by
    apply Map.ext
    funext n
    exact congrArg (fun f : telescopeSpectrum (restrict A).obj ⟶ telescopeSpectrum (restrict A).obj =>
      f.level n) (telescopeSpectrumFunctor.map_id (restrict A).obj)
  map_comp {A B C} f g := by
    apply Map.ext
    funext n
    exact congrArg (fun h : telescopeSpectrum (restrict A).obj ⟶ telescopeSpectrum (restrict C).obj =>
      h.level n) (telescopeSpectrumFunctor.map_comp (restriction.map f).hom (restriction.map g).hom)

def η : 𝟭 _ ⟶ Q.{u} where
  app := arrow
  naturality _ _ _ := by apply Map.ext; funext n; apply BasedMap.ext; intro x; rfl

end IndexGeometry.TOP05.StableTests.Tower

namespace IndexGeometry.TOP05.StableTests.Tower
open OrthogonalSpec
variable {a : ℕ}

def co (u : I) := Real.cos (u.val * (Real.pi / 2))
def si (u : I) := Real.sin (u.val * (Real.pi / 2))
attribute [-simp] Fin.succ_zero_eq_one Fin.succ_zero_eq_one'
lemma trig (u : I) : co u ^ 2 + si u ^ 2 = 1 := Real.cos_sq_add_sin_sq _

def turn (a : ℕ) (u : I) : V (a+2) →ₗᵢ[ℝ] V (a+2) :=
  LinearMap.isometryOfInner
    { toFun x := WithLp.toLp 2 (Fin.cons (co u * x 0 - si u * drop x 0)
        (Fin.cons (si u * x 0 + co u * drop x 0) (drop (drop x)).ofLp))
      map_add' := by
        intro x y
        ext i
        cases i using Fin.cases with
        | zero => simp [drop]; ring
        | succ i => cases i using Fin.cases <;> simp [drop] ; ring
      map_smul' := by
        intro r x
        ext i
        cases i using Fin.cases with
        | zero => simp [drop]; ring
        | succ i => cases i using Fin.cases <;> simp [drop] ; ring } (by
      intro x y
      simp [PiLp.inner_apply, Fin.sum_univ_succ, drop]
      linear_combination (x 0 * y 0 + x (Fin.succ 0) * y (Fin.succ 0)) * trig u)

@[simp] lemma turn_first (u : I) (x : V (a+2)) :
    turn a u x 0 = co u * x 0 - si u * x (Fin.succ 0) := rfl
@[simp] lemma turn_second (u : I) (x : V (a+2)) :
    turn a u x (Fin.succ 0) = si u * x 0 + co u * x (Fin.succ 0) := by
  simp [turn, LinearMap.isometryOfInner, drop]
@[simp] lemma turn_rest (u : I) (x : V (a+2)) (i : Fin a) :
    turn a u x i.succ.succ = x i.succ.succ := by
  simp [turn, LinearMap.isometryOfInner, drop]

def rotT (a : ℕ) (u : I) : Total (a+2) (a+2) := ⟨turn a u, 0, by simp⟩
def rot (a : ℕ) (u : I) : J (a+2) (a+2) := OnePoint.some (rotT a u)

lemma rotC (a : ℕ) : Continuous (rot a) := by
  apply OnePoint.continuous_coe.comp (f := rotT a)
  apply continuous_induced_rng.mpr
  refine (continuous_pi fun x => ?_).prodMk continuous_const
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (a+2) => ℝ)).comp
    (f := fun u => (turn a u x).ofLp)
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp [co,si]; fun_prop
  | succ i => cases i using Fin.cases <;> simp [co,si] <;> fun_prop

lemma rot_zero (a : ℕ) : rot a 0 = unit _ := by
  refine total_ext ?_ rfl
  intro x
  change turn a 0 x = x
  ext i
  cases i using Fin.cases with
  | zero => simp [co,si]
  | succ i => cases i using Fin.cases <;> simp [co,si]

def par (r : ℝ) : I := ⟨(((orderIsoIooNegOneOne ℝ) r).val + 1)/2, by
  obtain ⟨h,g⟩ := ((orderIsoIooNegOneOne ℝ) r).property
  constructor <;> linarith⟩

lemma circle_par (a : ℕ) (r : ℝ) : circle a (par r) = OnePoint.some (standard a r) := by
  have e : 2 * (par r).val - 1 = ((orderIsoIooNegOneOne ℝ) r).val := by
    unfold par; dsimp; ring
  unfold circle
  simp [e]

def edge (t : I) : Prop := t = 0 ∨ t = 1
lemma circle_edge (a : ℕ) {t : I} (h : edge t) : circle a t = ∞ := by
  rcases h with rfl|rfl <;> norm_num [circle]

lemma par_cases (t : I) : edge t ∨ ∃ r, t = par r := by
  by_cases h : edge t
  · exact .inl h
  have l : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => h (.inl (Subtype.ext e.symm)))
  have r : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => h (.inr (Subtype.ext e)))
  refine .inr ⟨(orderIsoIooNegOneOne ℝ).symm ⟨2*t.val-1,by constructor <;> linarith⟩,?_⟩
  apply Subtype.ext
  simp [par]

def pair (a : ℕ) (s t : I) := compose (circle (a+1) s) (circle a t)

lemma pair_rot (a : ℕ) (u : I) (r q : ℝ) :
    compose (rot a u) (pair a (par r) (par q)) =
      pair a (par (co u * r - si u * q)) (par (si u * r + co u * q)) := by
  unfold pair
  simp only [circle_par]
  apply total_ext
  · intro x
    change turn a u (inclusion _ (inclusion _ x)) = inclusion _ (inclusion _ x)
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => cases i using Fin.cases <;> simp
  · simp only [rotT, standard, zero_add]
    ext i
    cases i using Fin.cases with
    | zero => simp [sub_eq_add_neg]
    | succ i => cases i using Fin.cases <;> simp

lemma rot_end (a : ℕ) (r : ℝ) :
    compose (rot a 1) (shift (circle a (par (-r)))) = circle (a+1) (par r) := by
  rw [circle_par, circle_par]
  apply total_ext
  · intro x
    change turn a 1 (liftEmb (inclusion a) x) = inclusion _ x
    ext i
    cases i using Fin.cases with
    | zero => simp [co,si]
    | succ i => cases i using Fin.cases <;> simp [co,si,drop]
  · simp only [rotT, liftTotal, standard, zero_add]
    ext i
    cases i using Fin.cases with
    | zero => simp [co,si]
    | succ i => cases i using Fin.cases <;> simp [co,si]

lemma pair_edge (a : ℕ) {s t : I} (h : edge s ∨ edge t) : pair a s t = ∞ := by
  rcases h with h|h <;> simp [pair, circle_edge _ h]

lemma pair_infty {s t : I} (h : pair a s t = ∞) : edge s ∨ edge t := by
  rcases par_cases s with hs|⟨r,rfl⟩
  · exact Or.inl hs
  rcases par_cases t with ht|⟨q,rfl⟩
  · exact Or.inr ht
  simp only [pair, circle_par, compose] at h
  contradiction

lemma pair_inj {s t v w : I} (h : pair a s t = pair a v w) (hn : pair a s t ≠ ∞) :
    s = v ∧ t = w := by
  have hn' : pair a v w ≠ ∞ := h ▸ hn
  rcases par_cases s with hs|⟨r,rfl⟩
  · exact (hn (pair_edge _ (.inl hs))).elim
  rcases par_cases t with ht|⟨q,rfl⟩
  · exact (hn (pair_edge _ (.inr ht))).elim
  rcases par_cases v with hv|⟨r',rfl⟩
  · exact (hn' (pair_edge _ (.inl hv))).elim
  rcases par_cases w with hw|⟨q',rfl⟩
  · exact (hn' (pair_edge _ (.inr hw))).elim
  simp only [pair, circle_par, compose] at h
  have e := congrArg Total.vec (OnePoint.coe_injective h)
  constructor
  · apply congrArg par
    simpa [standard] using congrArg (fun x : V (a+2) => x 0) e
  · apply congrArg par
    simpa [standard] using congrArg (fun x : V (a+2) => x (Fin.succ 0)) e

lemma rot_inj (u : I) : Function.Injective (compose (a := a) (rot a u)) := by
  intro j k h
  cases j using OnePoint.rec <;> cases k using OnePoint.rec
  · rfl
  · contradiction
  · contradiction
  rename_i p q
  have e := OnePoint.coe_injective h
  apply total_ext
  · intro x
    exact (turn a u).injective (congrArg (fun z : Total a (a+2) => z.emb x) e)
  · apply (turn a u).injective
    simpa only [rotT, zero_add] using congrArg Total.vec e

abbrev Param := I × I × I
/-- Rotation of the two real coordinates in the compactified plane.
On the boundary there can be many representing pairs. The closed graph
lets us descend continuous families without a continuous choice of pair. -/
def relation (a : ℕ) (p : Param) (q : I × I) :=
  compose (rot a p.1) (pair a q.1 q.2) = pair a p.2.1 p.2.2

lemma solution (a : ℕ) (p : Param) : ∃ q, relation a p q := by
  obtain ⟨u,s,t⟩ := p
  by_cases h : edge s ∨ edge t
  · exact ⟨(s,t), by simp [relation, pair_edge _ h]⟩
  obtain ⟨r,rfl⟩ := (par_cases s).resolve_left (fun hs => h (.inl hs))
  obtain ⟨q,rfl⟩ := (par_cases t).resolve_left (fun ht => h (.inr ht))
  refine ⟨(par (co u*r + si u*q),par (co u*q - si u*r)), ?_⟩
  simp only [relation, pair_rot]
  congr 2
  · linear_combination r * trig u
  · linear_combination q * trig u

variable (X : OrthogonalSpectrum.{u})

/-- Act on the target by a rotation and on the two input coordinates
by its inverse. The quarter turn moves the structure coordinate past one
loop. The two signs on the structure coordinate cancel. -/
def crossAux (a k : ℕ) (u : I) (q : I × I) (x : stages X a (k+1)) :
    stages X (a+2) k :=
  act X k (compose (rot a u) (shift (circle a q.2))) (asPath x q.1)

lemma cross_base (k : ℕ) (u : I) {q : I × I} (x : stages X a (k+1))
    (h : pair a q.1 q.2 = ∞) : crossAux X a k u q x = (stages X (a+2) k).point := by
  unfold crossAux
  rcases pair_infty h with (h|h)|h
  · rw [h, (asPath x).source]; exact BasedMap.point_eq _
  · rw [h, (asPath x).target]; exact BasedMap.point_eq _
  · rw [circle_edge _ h]
    exact act_infty X k _

def cross (a k : ℕ) (p : Param) (x : stages X a (k+1)) :=
  crossAux X a k p.1 (solution a p).choose x

lemma cross_eq (k : ℕ) {p : Param} (x : stages X a (k+1)) {q : I × I}
    (e : relation a p q) : cross X a k p x = crossAux X a k p.1 q x := by
  unfold cross
  have h := rot_inj p.1 ((solution a p).choose_spec.trans e.symm)
  by_cases hn : pair a q.1 q.2 = ∞
  · exact (cross_base X k _ x (h.trans hn)).trans (cross_base X k _ x hn).symm
  · exact congrArg (fun r => crossAux X a k p.1 r x)
      (Prod.ext (pair_inj h.symm hn).1 (pair_inj h.symm hn).2).symm

lemma crossC (a k : ℕ) :
    Continuous (fun p : Param × stages X a (k+1) => cross X a k p.1 p.2) := by
  let S := {z : Param × I × I | relation a z.1 z.2}
  have pc : Continuous (fun q : I × I => pair a q.1 q.2) :=
    Enriched.compC.comp (((continuous_circle _).comp continuous_fst).prodMk
      ((continuous_circle _).comp continuous_snd))
  have hs : IsClosed S := isClosed_eq
    (Enriched.compC.comp (((rotC a).comp (continuous_fst.comp continuous_fst)).prodMk
      (pc.comp continuous_snd))) (pc.comp (continuous_snd.comp continuous_fst))
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  let f : S → Param := fun z => z.val.1
  have hf : Continuous f := continuous_fst.comp continuous_subtype_val
  have hp := hf.isProperMap.prodMap (isProperMap_id (X := stages X a (k+1)))
  have hq := hp.isClosedMap.isQuotientMap hp.continuous (by
    rintro ⟨p,x⟩
    exact ⟨(⟨(p,(solution a p).choose),(solution a p).choose_spec⟩,x),rfl⟩)
  apply hq.continuous_iff.mpr
  have hu := hf.comp (continuous_fst (Y := stages X a (k+1)))
  have hv := continuous_snd.comp (continuous_subtype_val.comp
    (continuous_fst (X := S) (Y := stages X a (k+1))))
  have ev : Continuous (fun p : Path (stages X (a+1) k).point (stages X (a+1) k).point × I =>
    p.1 p.2) := continuous_eval
  refine ((act_continuous X k).comp ((Enriched.compC.comp
    (((rotC a).comp hu.fst).prodMk (shift_continuous.comp
      ((continuous_circle a).comp hv.snd)))).prodMk
        (ev.comp (continuous_snd.prodMk hv.fst)))).congr ?_
  intro z
  exact (cross_eq X k z.2 z.1.property).symm

lemma cross_edge (k : ℕ) (u s t : I) (x : stages X a (k+1)) (h : edge s ∨ edge t) :
    cross X a k (u,s,t) x = (stages X (a+2) k).point := by
  apply cross_base
  apply rot_inj u
  exact ((solution a (u,s,t)).choose_spec.trans (pair_edge a h)).trans (compose_infty _).symm

lemma cross_zero (k : ℕ) (s t : I) (x : stages X a (k+1)) :
    cross X a k (0,s,t) x = act X k (shift (circle a t)) (asPath x s) := by
  rw [cross_eq X k x (q := (s,t)) (by simp [relation, rot_zero])]
  simp only [crossAux,rot_zero,unit_compose]

lemma cross_one (k : ℕ) (s t : I) (x : stages X a (k+1)) :
    cross X a k (1,s,t) x = act X k (circle (a+1) s) (asPath x t) := by
  rcases par_cases s with h|⟨r,rfl⟩
  · rw [cross_edge X k _ _ _ x (.inl h), circle_edge _ h]
    exact (act_infty X k _).symm
  have he : relation a (1,par r,t) (t,par (-r)) := by
    rcases par_cases t with ht|⟨q,rfl⟩
    · simp [relation,pair_edge _ (.inl ht),pair_edge _ (.inr ht)]
    · simp [relation,pair_rot,co,si]
  rw [cross_eq X k x he]
  simp only [crossAux, rot_end]

/-- On the image of the first unit the two coordinates occur together
as one Thom morphism. The paired rotation fixes this morphism throughout. -/
lemma cross_initial (u s t : I) (x : stages X a 0) :
    cross X a 0 (u,s,t) (step X a 0 x) =
      asPath (step X (a+1) 0 (act X 0 (circle a t) x)) s := by
  let q := (solution a (u,s,t)).choose
  change X.val.act (compose (rot a u) (shift (circle a q.2))) (X.val.act (circle a q.1) x) =
    X.val.act (circle (a+1) s) (X.val.act (circle a t) x)
  erw [← X.property.composition, ← X.property.composition, ← compose_assoc, shift_circle]
  exact congrArg (fun j => X.val.act j x) (solution a (u,s,t)).choose_spec

lemma cross_step (k : ℕ) (u s t : I) (x : stages X a (k+1)) :
    cross X a (k+1) (u,s,t) (step X a (k+1) x) =
      step X (a+2) k (cross X a k (u,s,t) x) := by
  unfold cross crossAux
  rw [step_eval]
  exact act_step X _ _ _

def leftTime (u : I) : I := Set.projIcc 0 1 zero_le_one (2 * u.val)
def rightTime (u : I) : I := Set.projIcc 0 1 zero_le_one (2 * u.val - 1)

structure StageHt (a k : ℕ) where
  run : I → I → stages X a k → stages X (a+1) k
  cont : Continuous (fun p : I × I × stages X a k => run p.1 p.2.1 p.2.2)
  start : ∀ t x, run 0 t x = act X k (circle a t) x
  finish : ∀ t x, run 1 t x = (loopTower (restrict X).obj k).structureMap a (suspMk _ t x)
  boundary : ∀ u t x, edge t → run u t x = (stages X (a+1) k).point
  based : ∀ u t, run u t (stages X a k).point = (stages X (a+1) k).point

variable {X} {k : ℕ}

/-- Rotate across the outermost loop during the first half of the
interval, then perform the remaining rotations on the inner loops. -/
def nextEval (H : StageHt X (a+1) k) (u t : I) (x : stages X a (k+1)) (s : I) :=
  if u.val ≤ 1/2 then cross X a k (leftTime u,s,t) x
  else H.run (rightTime u) s (asPath x t)

lemma nextC (H : StageHt X (a+1) k) :
    Continuous (fun p : (I × I × stages X a (k+1)) × I =>
      nextEval H p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold nextEval
  apply continuous_if_le (by fun_prop) continuous_const
  · apply Continuous.continuousOn
    exact (crossC X a k).comp (f := fun p : (I × I × stages X a (k+1)) × I =>
      ((leftTime p.1.1,p.2,p.1.2.1),p.1.2.2)) (by unfold leftTime; fun_prop)
  · apply Continuous.continuousOn
    have ev : Continuous (fun p : Path (stages X (a+1) k).point (stages X (a+1) k).point × I =>
      p.1 p.2) := continuous_eval
    exact H.cont.comp ((show Continuous (fun p : (I × I × stages X a (k+1)) × I =>
      rightTime p.1.1) by unfold rightTime; fun_prop).prodMk (continuous_snd.prodMk
        (ev.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst))))))
  · intro p e
    have l : leftTime p.1.1 = 1 := by simp [leftTime, e]
    have r : rightTime p.1.1 = 0 := by simp [rightTime, e]
    erw [l,r,cross_one,H.start]

lemma nextEdge (H : StageHt X (a+1) k) (u t : I) (x : stages X a (k+1))
    {s : I} (hs : edge s) : nextEval H u t x s = (stages X (a+2) k).point := by
  unfold nextEval
  split
  · exact cross_edge X _ _ _ _ _ (.inl hs)
  · exact H.boundary _ _ _ hs

def more (H : StageHt X (a+1) k) : StageHt X a (k+1) := by
  let g : C((I × I × stages X a (k+1)) × I, stages X (a+2) k) :=
    ⟨fun p => nextEval H p.1.1 p.1.2.1 p.1.2.2 p.2, nextC H⟩
  let f (u t : I) (x : stages X a (k+1)) :
      Path (stages X (a+2) k).point (stages X (a+2) k).point :=
    ⟨g.curry (u,t,x),nextEdge H u t x (.inl rfl),nextEdge H u t x (.inr rfl)⟩
  refine ⟨f, continuous_induced_rng.mpr g.curry.continuous, ?_, ?_, ?_, ?_⟩
  · intro t x
    apply loop_ext
    intro s
    change nextEval H 0 t x s = _
    have e : leftTime 0 = 0 := by simp [leftTime]
    rw [nextEval, ite_eq_left (by norm_num), e, cross_zero]
    rfl
  · intro t x
    apply loop_ext
    intro s
    change nextEval H 1 t x s = _
    have e : rightTime 1 = 1 := by norm_num [rightTime]
    rw [nextEval, ite_eq_right (by norm_num), e]
    exact H.finish _ _
  · intro u t x h
    apply loop_ext
    intro s
    change nextEval H u t x s = (stages X (a+2) k).point
    have he : asPath x t = (stages X (a+1) k).point := by
      rcases h with rfl|rfl
      · exact (asPath x).source
      · exact (asPath x).target
    unfold nextEval
    split
    · exact cross_edge X _ _ _ _ _ (.inr h)
    · erw [he,H.based]
  · intro u t
    apply loop_ext
    intro s
    change nextEval H u t _ s = (stages X (a+2) k).point
    unfold nextEval
    split
    · exact (act X k _).point_eq
    · exact H.based _ _

def deform (X : OrthogonalSpectrum.{u}) : (k a : ℕ) → StageHt X a k
  | 0, a =>
    { run := fun _ t x => act X 0 (circle a t) x
      cont := (act_continuous X 0).comp
        (((continuous_circle a).comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))
      start := fun _ _ => rfl
      finish := fun _ _ => rfl
      boundary := by intro _ t x h; rw [circle_edge _ h]; exact act_infty X _ _
      based := fun _ t => (act X 0 (circle a t)).point_eq }
  | k+1, a => more (deform X k (a+1))

lemma deform_eval (u t s : I) (x : stages X a (k+1)) :
    asPath ((deform X (k+1) a).run u t x) s =
      nextEval (deform X k (a+1)) u t x s := rfl

/-- The homotopies agree exactly on the seams of the reduced telescope.
On an added innermost loop the last rotation acts trivially by cross_initial. -/
lemma deform_step (u t : I) (x : stages X a k) :
    (deform X (k+1) a).run u t (step X a k x) =
      step X (a+1) k ((deform X k a).run u t x) := by
  induction k generalizing u t a with
  | zero =>
    apply loop_ext
    intro s
    rw [deform_eval]
    unfold nextEval
    split
    · exact cross_initial X _ _ _ _
    · rfl
  | succ k ih =>
    apply loop_ext
    intro s
    rw [deform_eval, step_eval, deform_eval]
    unfold nextEval
    split
    · exact cross_step X _ _ _ _ _
    · rw [step_eval]
      exact ih (a := a+1) (rightTime u) s (asPath x t)

open private continuous_into_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement_LoopTelescope
variable (X)

def levelHt (a : ℕ) (u t : I) : BasedMap (tel X a) (tel X (a+1)) :=
  telescopeMap (fun k => ⟨⟨(deform X k a).run u t, (deform X k a).cont.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩,
      (deform X k a).based u t⟩) (fun _ x => deform_step u t x)

abbrev Coord := I × I

lemma levelC (a : ℕ) :
    Continuous (fun p : Coord × tel X a => levelHt X a p.1.1 p.1.2 p.2) := by
  let f : Coord × raw X a → raw X (a+1) := fun p => levelHt X a p.1.1 p.1.2 p.2
  have hf : Continuous f := by
    apply (isQuotientMap_quot_mk (r := TelescopeRel (stages X a) (step X a))).continuous_lift_prod_right
    let g : (Σ k, (I × stages X a k) × Coord) → raw X (a+1) := fun p =>
      rawTelescopeStrip (step X (a+1)) p.1
        (p.2.1.1, (deform X p.1 a).run p.2.2.1 p.2.2.2 p.2.1.2)
    have hg : Continuous g := by
      apply continuous_sigma
      intro k
      exact (rawTelescopeStrip (step X (a+1)) k).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((deform X k a).cont.comp ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_snd.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)))))
    exact (hg.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap
  let _ : UCompactlyGeneratedSpace.{u} (tel X a) :=
    (ConvenientStages.telescopeStages_isCGWH (restrict X) a).1
  let _ := LevelModel.compactLeft Coord (tel X a)
  let p : C(Coord × tel X a, Coord × raw X a) :=
    (ContinuousMap.id _).prodMap (telescopeToRaw (restrict X).obj a).hom
  exact @continuous_into_kification (Coord × tel X a) (raw X (a+1)) _ _ _ _
    (@Continuous.comp (Coord × tel X a) (Coord × raw X a) (raw X (a+1)) _ _ _ p _ hf p.continuous)

lemma level_edge (u t : I) (x : tel X a) (h : edge t) :
    levelHt X a u t x = (tel X (a+1)).point := by
  refine Quot.inductionOn x ?_
  rintro ⟨k,s,y⟩
  exact (congrArg (telescopeMk (step X (a+1)) k s) ((deform X k a).boundary u t y h)).trans
    (Quot.sound (.ray k s))

abbrev ort (X : OrthogonalSpectrum.{u}) := (restrict (obj X)).obj
abbrev seqTel (X : OrthogonalSpectrum.{u}) := telescopeSpectrum (restrict X).obj

lemma level_zero (t : I) (x : tel X a) :
    levelHt X a 0 t x = (ort X).structureMap a (suspMk _ t x) := by
  refine Quot.inductionOn x ?_
  rintro ⟨k,s,y⟩
  exact congrArg (telescopeMk (step X (a+1)) k s) ((deform X k a).start t y)

lemma level_one (t : I) (x : tel X a) :
    levelHt X a 1 t x = (seqTel X).structureMap a (suspMk _ t x) := by
  refine Quot.inductionOn x ?_
  rintro ⟨k,s,y⟩
  exact congrArg (telescopeMk (step X (a+1)) k s) ((deform X k a).finish t y)

open scoped Topology.Homotopy

def structureHt (a : ℕ) :
    ((ort X).structureMap a).hom.HomotopyRel ((seqTel X).structureMap a).hom
      {(suspension (tel X a)).point} := by
  let f : C(I × (I × tel X a), tel X (a+1)) :=
    ⟨fun p => levelHt X a p.1 p.2.1 p.2.2, (levelC X a).comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))⟩
  have e (u : I) (p : I × tel X a) (hp : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = (tel X a).point) :
      f (u,p) = (tel X (a+1)).point := by
    rcases hp with h|h|h
    · exact level_edge X _ _ _ (.inl h)
    · exact level_edge X _ _ _ (.inr h)
    · exact (congrArg (levelHt X a u p.1) h).trans (levelHt X a u p.1).point_eq
  let H : C(I × suspension (tel X a), tel X (a+1)) :=
    liftInterval (r := collapseRel (fun p : I × tel X a =>
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 = (tel X a).point)) f
      (fun u p q h => (e u p h.1).trans (e u q h.2).symm)
  exact {
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := fun z => Quot.inductionOn z (fun p => level_zero X p.1 p.2)
    map_one_left := fun z => Quot.inductionOn z (fun p => level_one X p.1 p.2)
    prop' := by
      intro u z hz
      change z = (suspension (tel X a)).point at hz
      subst z
      exact (level_edge X u 0 (tel X a).point (.inl rfl)).trans
        ((ort X).structureMap a).point_eq.symm }

def adjointHt (a : ℕ) :
    (adjoint ((ort X).structureMap a)).hom.Homotopy
      (adjoint ((seqTel X).structureMap a)).hom := by
  let f : C((I × tel X a) × I, tel X (a+1)) :=
    ⟨fun p => levelHt X a p.1.1 p.2 p.1.2, (levelC X a).comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))⟩
  exact {
    toFun := fun p => ⟨f.curry p,level_edge X _ _ _ (.inl rfl),level_edge X _ _ _ (.inr rfl)⟩
    continuous_toFun := continuous_induced_rng.mpr f.curry.continuous
    map_zero_left := fun x => loop_ext fun t => level_zero X t x
    map_one_left := fun x => loop_ext fun t => level_one X t x }

theorem isOmega : Sequential.isOmegaSpectrum (restriction.obj (obj X)) := by
  intro n
  exact (JointTopology.Homotopy.HWeakLaws.homotopyInvariant ⟨adjointHt X n⟩).mpr
    (OmegaAdjoints.telescopeSpectrum_isOmega (restrict X) n)

open private piMap_eq_of_basedHomotopy from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

/-- The two structure maps induce identical transitions after taking
homotopy groups. The identity components give an isomorphism of diagrams. -/
def compare (j : ℤ) : stablePiDiagram (ort X) j ⟶ stablePiDiagram (seqTel X) j :=
  NatTrans.ofSequence (fun n => 𝟙 ((stablePiDiagram (ort X) j).obj n)) (by
    intro n
    erw [Category.comp_id, Category.id_comp]
    unfold stablePiDiagram
    simp only [Functor.ofSequence_map_homOfLE_succ]
    erw [piMap_eq_of_basedHomotopy (structureHt X (tailStart j + n)) (excessDegree j + n + 1)]
    rfl)

open CategoryTheory.Limits
theorem stable : Sequential.stableEquivalences (restriction.map (arrow X)) := by
  intro j
  have : IsIso (compare X j) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun n =>
      inferInstanceAs (IsIso (𝟙 ((stablePiDiagram (ort X) j).obj n)))
  have eq : stablePiNatTrans (restriction.map (arrow X)).hom j ≫ compare X j =
      stablePiNatTrans (telescopeUnit (restrict X)) j := by
    apply NatTrans.ext
    funext n
    exact Category.comp_id ((stablePiNatTrans (restriction.map (arrow X)).hom j).app n)
  change IsIso (colim.map (stablePiNatTrans (restriction.map (arrow X)).hom j))
  erw [← isIso_comp_right_iff _ (colim.map (compare X j)), ← Functor.map_comp, eq]
  exact telescopeUnit_stableEquivalence (restrict X) j

end IndexGeometry.TOP05.StableTests.Tower

namespace IndexGeometry.TOP05.StableTests

theorem replacement : StableTestsSpec.replacement.{u} :=
  ⟨Tower.Q, Tower.η, fun X => ⟨Tower.isOmega X, Tower.stable X⟩⟩

theorem orthogonal : StableTestsSpec.orthogonal.{u} :=
  orthogonalOfReplacement replacement

end IndexGeometry.TOP05.StableTests

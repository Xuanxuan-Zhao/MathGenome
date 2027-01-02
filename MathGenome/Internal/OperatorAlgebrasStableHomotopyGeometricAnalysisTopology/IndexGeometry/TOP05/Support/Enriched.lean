import Mathlib.CategoryTheory.Adjunction.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Enriched
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Orthogonal

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory Topology
open scoped OnePoint unitInterval RealInnerProductSpace
namespace IndexGeometry.TOP05.Enriched
open OrthogonalSpec EnrichedSpec
universe u
variable {a b c d e g : ℕ}
set_option maxHeartbeats 200000

private theorem extend (F : J a b → J c d → J e g)
    (f : Total a b × Total c d → Total e g)
    (hl : ∀ y, F ∞ y = ∞) (hr : ∀ x, F x ∞ = ∞)
    (hf : ∀ x y, F (OnePoint.some x) (OnePoint.some y) = OnePoint.some (f (x,y)))
    (hc : Continuous f)
    (hn : ∀ p, ‖(f p).vec‖ ^ 2 = ‖p.1.vec‖ ^ 2 + ‖p.2.vec‖ ^ 2) :
    Continuous (fun p : J a b × J c d => F p.1 p.2) := by
  let i : Total a b × Total c d → J a b × J c d := Prod.map OnePoint.some OnePoint.some
  have hi : IsOpenEmbedding i := OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
  apply continuous_def.mpr
  intro s hs
  let A := (fun p => OnePoint.some (f p)) ⁻¹' s
  have ho : IsOpen A := hs.2.preimage hc
  by_cases h : ∞ ∈ s
  · have hk : IsCompact Aᶜ := by
      obtain ⟨R,hR⟩ := (hs.1 h).exists_bound_of_continuousOn
        (closed_coords (a := e) (b := g)).continuous.snd.continuousOn
      apply ((compact_disk R).prod (compact_disk R)).of_isClosed_subset ho.isClosed_compl
      intro p hp
      have hh : ‖(f p).vec‖ ≤ R := hR (f p) hp
      change ‖p.1.vec‖ ≤ R ∧ ‖p.2.vec‖ ≤ R
      constructor <;> apply le_trans _ hh <;>
        nlinarith [hn p, sq_nonneg ‖p.1.vec‖, sq_nonneg ‖p.2.vec‖, norm_nonneg (f p).vec]
    apply isClosed_compl_iff.mp
    convert (hk.image hi.continuous).isClosed using 1
    ext ⟨x,y⟩
    cases x using OnePoint.rec <;> cases y using OnePoint.rec <;>
      simp [i, A, Set.mem_image, Prod.map, hl, hr, hf, h]
  · convert hi.isOpenMap A ho using 1
    ext ⟨x,y⟩
    cases x using OnePoint.rec <;> cases y using OnePoint.rec <;>
      simp [i, A, Set.mem_image, Prod.map, hl, hr, hf, h]

private theorem ev : Continuous (fun p : Total a b × V a => p.1.emb p.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun p => p.emb.isometry.lipschitzWith)
    (fun x => (continuous_apply x).comp closed_coords.continuous.fst)

theorem compC : Continuous (fun p : J b c × J a b => compose p.1 p.2) := by
  let f : Total b c × Total a b → Total a c := fun p =>
    ⟨p.1.emb.comp p.2.emb, p.1.vec + p.1.emb p.2.vec, fun x => by
      change ⟪p.1.vec + p.1.emb p.2.vec, p.1.emb (p.2.emb x)⟫ = 0
      rw [inner_add_left, p.1.perp, p.1.emb.inner_map_map, p.2.perp, add_zero]⟩
  refine extend compose f infty_compose compose_infty (fun _ _ => rfl) ?_ ?_
  · apply continuous_induced_rng.mpr
    refine (continuous_pi fun x => ev.comp (continuous_fst.prodMk
      (((continuous_apply x).comp closed_coords.continuous.fst).comp continuous_snd))).prodMk ?_
    exact (closed_coords.continuous.snd.comp continuous_fst).add
      (ev.comp (continuous_fst.prodMk (closed_coords.continuous.snd.comp continuous_snd)))
  · intro p
    simpa [f, sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      p.1.vec (p.1.emb p.2.vec) (p.1.perp _)

private def sumV (x : V a) (y : V b) := (split a b).symm (WithLp.toLp 2 (x,y))
private theorem sumC : Continuous (fun p : V a × V b => sumV p.1 p.2) :=
  (split a b).symm.continuous.comp (WithLp.prod_continuous_toLp ..)

theorem dsC : Continuous (fun p : J a b × J c d => directSum p.1 p.2) := by
  let f : Total a b × Total c d → Total (a+c) (b+d) := fun p =>
    ⟨(split b d).symm.toLinearIsometry.comp
      ((block p.1.emb p.2.emb).comp (split a c).toLinearIsometry),
     sumV p.1.vec p.2.vec, fun x => by
       change ⟪(split b d).symm _, (split b d).symm _⟫ = _
       rw [LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
       exact (congrArg₂ (· + ·) (p.1.perp ((split a c x).ofLp.1))
         (p.2.perp ((split a c x).ofLp.2))).trans (add_zero _)⟩
  refine extend directSum f (by intro y; cases y <;> rfl) (by intro x; cases x <;> rfl)
    (fun _ _ => rfl) ?_ ?_
  · apply continuous_induced_rng.mpr
    have hv : Continuous (fun p : Total a b × Total c d => sumV p.1.vec p.2.vec) :=
      sumC.comp (f := fun p : Total a b × Total c d => (p.1.vec,p.2.vec))
        (Continuous.prodMk ((@closed_coords a b).continuous.snd.comp continuous_fst)
          ((@closed_coords c d).continuous.snd.comp continuous_snd))
    refine Continuous.prodMk ?_ hv
    apply continuous_pi
    intro x
    change Continuous (fun p : Total a b × Total c d => sumV (p.1.emb ((split a c x).ofLp.1)) (p.2.emb ((split a c x).ofLp.2)))
    exact sumC.comp (f := fun p : Total a b × Total c d => (p.1.emb ((split a c x).ofLp.1), p.2.emb ((split a c x).ofLp.2))) ((((continuous_apply _).comp (@closed_coords a b).continuous.fst).comp continuous_fst).prodMk
      (((continuous_apply _).comp (@closed_coords c d).continuous.fst).comp continuous_snd))
  · intro p
    unfold f sumV
    rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    rfl

theorem indexing : EnrichedSpec.indexing := by
  refine ⟨fun _ _ _ => compC, fun _ _ f => ⟨unit_compose f, compose_unit f,
    fun _ => ⟨infty_compose f,compose_infty f⟩⟩, fun _ _ _ _ => compose_assoc,
    fun _ _ _ _ => dsC, ?_, ?_, ?_⟩
  · intro a b c d f; cases f <;> exact ⟨rfl,rfl⟩
  · intro a b
    apply congrArg OnePoint.some
    apply closed_coords.injective
    apply Prod.ext
    · funext x
      exact (split a b).symm_apply_apply x
    · exact map_zero (split a b).symm
  · intro a b c d e g f h i j
    cases f using OnePoint.rec <;> cases h using OnePoint.rec <;>
      cases i using OnePoint.rec <;> cases j using OnePoint.rec <;> try rfl
    rename_i f h i j
    apply congrArg OnePoint.some
    apply closed_coords.injective
    apply Prod.ext
    · funext x
      change (split c g).symm (block f.emb i.emb (split b e ((split b e).symm _))) = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    · change (split c g).symm _ + (split c g).symm
        (block f.emb i.emb (split b e ((split b e).symm _))) = _
      rw [LinearIsometryEquiv.apply_symm_apply, ← map_add]
      rfl

open private compactlyGenerated_prod_compact backwardShift_isCGWH from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

variable (K : Spaces.Objects.{u})
def cell (j : J a b) (x : K.val) : (free a K).level b :=
  Quot.mk _ (ULift.up j,x)

theorem cellQ : IsQuotientMap (fun p : J a b × K.val => cell K p.1 p.2) := by
  let A := ULift.{u} (J a b)
  let : UCompactlyGeneratedSpace.{u} K.val := K.property.1
  let : UCompactlyGeneratedSpace.{u} (K.val × A) := compactlyGenerated_prod_compact A
  let e := Homeomorph.prodComm K.val A
  let : UCompactlyGeneratedSpace.{u} (A × K.val) :=
    uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
  have h : IsQuotientMap (X := A × K.val) (Y := (free a K).level b)
      (fun p => cell K p.1.down p.2) := by
    have ht := eq_compactlyGenerated.{u} (X := A × K.val)
    exact (show IsQuotientMap (X := A × K.val) (Y := (free a K).level b)
      (fun p => cell K p.1.down p.2) from by
        conv => arg @3; rw [ht]
        exact @isQuotientMap_quot_mk (A × K.val) (TopologicalSpace.compactlyGenerated.{u} _) _)
  exact h.comp (Homeomorph.prodCongr (Homeomorph.ulift (X := J a b)).symm
    (Homeomorph.refl K.val)).isQuotientMap

theorem cellBase (j : J a b) (x : K.val) (h : j = ∞ ∨ x = K.val.point) :
    cell K j x = ((free a K).level b).point :=
  Quot.sound ⟨h.imp_left (congrArg ULift.up), .inl rfl⟩

theorem cellAct (f : J b c) (j : J a b) (x : K.val) :
    (free a K).act f (cell K j x) = cell K (compose f j) x := rfl

theorem freeSpec (a : ℕ) : IsSpectrum (free a K) where
  convenient n := smash_isCGWH _ _ (show IsCGWH (homSpace a n) from
    ⟨inferInstanceAs (UCompactlyGeneratedSpace.{u} (ULift.{u} (J a n))),
      weakHausdorff_of_t2 (A := ULift.{u} (J a n))⟩) K.property
  continuous m n := by
    apply (cellQ K).continuous_lift_prod_right
    exact (cellQ K).continuous.comp
      ((compC.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  infinity m n x := by
    obtain ⟨⟨j,y⟩,rfl⟩ := (cellQ K).surjective x
    exact cellBase K _ y (.inl (infty_compose j))
  based j := cellBase K _ _ (.inr rfl)
  identity n x := by
    obtain ⟨⟨j,y⟩,rfl⟩ := (cellQ K).surjective x
    exact congrArg (fun k => cell K k y) (unit_compose j)
  composition j i x := by
    obtain ⟨⟨k,y⟩,rfl⟩ := (cellQ K).surjective x
    exact congrArg (fun k => cell K k y) (compose_assoc j i k).symm

def F (a : ℕ) : OrthogonalSpectrum.{u} := ⟨free a K, freeSpec K a⟩

def generator (a : ℕ) : BasedMap K.val ((F K a).val.level a) :=
  ⟨⟨gen a K,(cellQ K).continuous.comp (continuous_const.prodMk continuous_id)⟩,
    cellBase K _ _ (.inr rfl)⟩

variable {K} {X : OrthogonalSpectrum.{u}}
def freeLift (f : BasedMap K.val (X.val.level a)) : Map (F K a) X where
  level n := by
    let g : ULift.{u} (J a n) × K.val → X.val.level n := fun p => X.val.act p.1.down (f p.2)
    have hb (p : ULift.{u} (J a n) × K.val) (h : p.1 = ⟨∞⟩ ∨ p.2 = K.val.point) :
        g p = (X.val.level n).point := by
      unfold g
      rcases h with h|h
      · rw [h]; exact X.property.infinity _ _ _
      · rw [h, f.point_eq]; exact X.property.based _
    refine ⟨⟨Quot.lift g (fun p q h => (hb p h.1).trans (hb q h.2).symm), ?_⟩, hb _ (.inl rfl)⟩
    apply (cellQ K).continuous_iff.mpr
    exact (X.property.continuous a n).comp (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd))
  natural := by
    intro m n j x
    obtain ⟨⟨k,y⟩,rfl⟩ := (cellQ K).surjective x
    exact X.property.composition j k (f y)

theorem cell_formula (f : Map (F K a) X) (j : J a b) (x : K.val) :
    f.level b (cell K j x) = X.val.act j (f.level a (gen a K x)) := by
  have h := f.natural j (gen a K x)
  change f.level b (cell K (compose j (unit a)) x) = _ at h
  rwa [compose_unit] at h

def freeEquiv : Map (F K a) X ≃ BasedMap K.val (X.val.level a) where
  toFun f := (f.level a).comp (generator K a)
  invFun := freeLift
  left_inv f := by
    apply Map.ext; funext n; apply BasedMap.ext; intro z
    obtain ⟨⟨k,y⟩,rfl⟩ := (cellQ K).surjective z
    exact (cell_formula f k y).symm
  right_inv f := BasedMap.ext fun x => X.property.identity a (f x)

theorem freeLaw : EnrichedSpec.freeLaw.{u} := by
  intro m K
  refine ⟨freeSpec K m, fun X => ⟨freeEquiv, fun f x => rfl, ?_⟩⟩
  intro T f
  constructor
  · intro h
    exact (h m).comp (continuous_fst.prodMk ((generator K m).hom.continuous.comp continuous_snd))
  · intro h n
    apply (cellQ K).continuous_lift_prod_right
    exact ((X.property.continuous m n).comp (continuous_snd.fst.prodMk
      (h.comp (continuous_fst.prodMk continuous_snd.snd)))).congr
        fun p => (cell_formula (f p.1) p.2.1 p.2.2).symm

variable (E : Seq.{u})

theorem injectQ (n : ℕ) : IsQuotientMap (inject E n) :=
  isQuotientMap_quotient_mk'.comp isQuotientMap_quot_mk

theorem injC (m n : ℕ) : Continuous (fun p : J m n × E.obj.stage m => inject E n ⟨m,p⟩) :=
  (injectQ E n).continuous.comp continuous_sigmaMk

theorem injBase (p : Terms E a) (h : degenerate E a p) :
    inject E a p = ((prolongation E).level a).point :=
  congrArg (fun z : coend E a => (Quotient.mk _ z : weakHausdorffReflection (coend E a)))
    (Quot.sound (Balance.collapse _ _ h (.inl rfl)))

theorem param {T Y : Type*} [TopologicalSpace T] [LocallyCompactSpace T] [TopologicalSpace Y]
    {n : ℕ} {f : T × (prolongation E).level n → Y}
    (h : ∀ m, Continuous (fun p : T × J m n × E.obj.stage m => f (p.1, inject E n ⟨m,p.2⟩))) :
    Continuous f := by
  apply (injectQ E n).continuous_lift_prod_right
  let g : (Σ m, (J m n × E.obj.stage m) × T) → Y :=
    fun p => f (p.2.2, inject E n ⟨p.1,p.2.1⟩)
  have hg : Continuous g := continuous_sigma fun m => (h m).comp continuous_swap
  exact (hg.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap

theorem prolongSpec : IsSpectrum (prolongation E) where
  convenient n := weakHausdorffReflection_isCGWH (coendCG E n)
  continuous m n := by
    apply param E
    intro i
    exact (injC E i n).comp
      ((compC.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  infinity m n x := by
    obtain ⟨⟨i,j,y⟩,rfl⟩ := inject_surjective E m x
    exact injBase E _ (.inl (infty_compose j))
  based j := (reflectMap (coendCG E _) (coendMap E j)).point_eq
  identity n x := by
    obtain ⟨⟨i,j,y⟩,rfl⟩ := inject_surjective E n x
    rw [prolongation_act, unit_compose]
  composition := by
    intro l m n j i x
    obtain ⟨⟨k,r,y⟩,rfl⟩ := inject_surjective E l x
    simp only [prolongation_act, compose_assoc]
    rfl

def P : OrthogonalSpectrum.{u} := ⟨prolongation E, prolongSpec E⟩

def kanUnit : E ⟶ restrict (P E) := ObjectProperty.homMk {
  level := fun n => ⟨⟨eta E n,(injC E n n).comp (continuous_const.prodMk continuous_id)⟩,
    injBase E _ (.inr rfl)⟩
  commute := by
    intro n t x
    change inject E (n+1) ⟨n+1,unit _,_⟩ = inject E (n+1) ⟨n,compose (circle n t) (unit n),x⟩
    rw [← inject_step,unit_compose,compose_unit] }

variable {E}

def kanLevel (f : E ⟶ restrict X) (n : ℕ) :
    BasedMap ((P E).val.level n) (X.val.level n) := by
  let g : Terms E n → X.val.level n := fun p => X.val.act p.2.1 (f.hom.level p.1 p.2.2)
  have hb (p : Terms E n) (h : degenerate E n p) : g p = (X.val.level n).point := by
    unfold g
    rcases h with h|h
    · rw [h]; exact X.property.infinity _ _ _
    · rw [h, (f.hom.level _).point_eq]; exact X.property.based _
  apply reflectionDesc (X.property.convenient n).2 (X := coend E n)
  refine ⟨⟨Quot.lift g ?_, ?_⟩, hb _ (.inl rfl)⟩
  · intro p q h
    cases h with
    | collapse p q hp hq => exact (hb p hp).trans (hb q hq).symm
    | step m j t x =>
      dsimp only [g]
      rw [f.hom.commute]
      exact X.property.composition j (circle m t) _
  · apply continuous_quot_lift
    apply continuous_sigma
    intro m
    exact (X.property.continuous m n).comp
      (continuous_fst.prodMk ((f.hom.level m).hom.continuous.comp continuous_snd))

def kanLift (f : E ⟶ restrict X) : Map (P E) X where
  level := kanLevel f
  natural := by
    intro m n j z
    obtain ⟨⟨i,k,y⟩,rfl⟩ := inject_surjective E m z
    exact X.property.composition j k (f.hom.level i y)

theorem inj_formula (f : Map (P E) X) (j : J a b) (x : E.obj.stage a) :
    f.level b (inject E b ⟨a,j,x⟩) = X.val.act j (f.level a (eta E a x)) := by
  have h := f.natural j (eta E a x)
  change f.level b (inject E b ⟨a,compose j (unit a),x⟩) = _ at h
  rwa [compose_unit] at h

def kanEquiv : Map (P E) X ≃ (E ⟶ restrict X) where
  toFun f := kanUnit E ≫ restriction.map (show P E ⟶ X from f)
  invFun := kanLift
  left_inv f := by
    apply Map.ext; funext n; apply BasedMap.ext; intro z
    obtain ⟨⟨i,k,y⟩,rfl⟩ := inject_surjective E n z
    exact (inj_formula f k y).symm
  right_inv f := ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x =>
    X.property.identity n (f.hom.level n x))

theorem kanLaw : EnrichedSpec.kanLaw.{u} := by
  refine ⟨prolongSpec, ?_, ?_⟩
  · intro E D f
    refine ⟨⟨prolongMap f, ?_⟩,rfl⟩
    intro m n j z
    obtain ⟨⟨i,k,y⟩,rfl⟩ := inject_surjective E m z
    rfl
  · intro E X
    refine ⟨kanEquiv, fun _ _ _ => rfl, ?_⟩
    intro T f
    constructor
    · intro h n
      exact (h n).comp (continuous_fst.prodMk
        (((kanUnit E).hom.level n).hom.continuous.comp continuous_snd))
    · intro h n
      apply param E
      intro i
      exact ((X.property.continuous i n).comp (continuous_snd.fst.prodMk
        ((h i).comp (continuous_fst.prodMk continuous_snd.snd)))).congr
          fun p => (inj_formula (f p.1) p.2.1 p.2.2).symm

abbrev S := Sequential.suspensionSpectrumOf.{u}
def seqLevel (f : BasedMap K.val (E.obj.stage 0)) :
    ∀ n, BasedMap ((S K).obj.stage n) (E.obj.stage n)
  | 0 => f
  | n+1 => (E.obj.structureMap n).comp (suspMap (seqLevel f n))

theorem seqZero (K : Spaces.Objects.{u}) : SeqFree (S K) 0 K (BasedMap.id _) := by
  intro E
  constructor
  · intro f g h
    apply ObjectProperty.hom_ext _
    apply SpectrumMap.ext
    intro n
    induction n with
    | zero => exact fun x => congrArg (fun k : BasedMap K.val (E.obj.stage 0) => k x) h
    | succ n ih =>
      intro x
      change suspension ((S K).obj.stage n) at x
      refine Quot.inductionOn x ?_
      rintro ⟨t,y⟩
      exact (f.hom.commute n t y).trans
        ((congrArg (fun z => E.obj.structureMap n (suspMk _ t z)) (ih y)).trans
          (g.hom.commute n t y).symm)
  · intro f
    refine ⟨ObjectProperty.homMk ⟨seqLevel f, ?_⟩, rfl⟩
    intro n t x
    rw [seqLevel]
    rfl

theorem seqExists (m : ℕ) (K : Spaces.Objects.{u}) :
    ∃ (D : Seq.{u}) (i : BasedMap K.val (D.obj.stage m)), SeqFree D m K i := by
  induction m with
  | zero => exact ⟨_,_,seqZero K⟩
  | succ m ih =>
    obtain ⟨D,i,hi⟩ := ih
    let B : Seq := ⟨backwardShift D.obj, backwardShift_isCGWH _ D.property⟩
    refine ⟨B,i,?_⟩
    intro Y
    let Z := Sequential.forwardLevelShift Y
    let drop : (B ⟶ Y) → (D ⟶ Z) := fun f => ObjectProperty.homMk
      ⟨fun n => f.hom.level (n+1),fun n => f.hom.commute (n+1)⟩
    have hd : Function.Bijective drop := by
      constructor
      · intro f g h
        apply ObjectProperty.hom_ext _
        apply SpectrumMap.ext
        rintro (_|n) x
        · change PUnit at x
          cases x
          exact (f.hom.level 0).point_eq.trans (g.hom.level 0).point_eq.symm
        · exact congrArg (fun k : D ⟶ Z => k.hom.level n x) h
      · intro f
        let level : ∀ n, BasedMap (B.obj.stage n) (Y.obj.stage n)
          | 0 => BasedMap.const _ _
          | n+1 => f.hom.level n
        refine ⟨ObjectProperty.homMk ⟨level,?_⟩,rfl⟩
        rintro (_|n) t x
        · change f.hom.level 0 (D.obj.stage 0).point =
            Y.obj.structureMap 0 (suspMk _ t (Y.obj.stage 0).point)
          rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]
          exact (Y.obj.structureMap 0).point_eq.symm
        · exact f.hom.commute n t x
    exact (hi Z).comp hd

theorem proFree {i : BasedMap K.val (E.obj.stage a)} (hi : SeqFree E a K i) :
    Nonempty (P E ≅ F K a) := by
  let j := ((kanUnit E).hom.level a).comp i
  have h (Y : OrthogonalSpectrum.{u}) :
      Function.Bijective (fun f : Map (P E) Y => (f.level a).comp j) :=
    (hi (restrict Y)).comp (kanEquiv (E := E) (X := Y)).bijective
  obtain ⟨f,hf⟩ := (h (F K a)).surjective (generator K a)
  let g := freeLift (X := P E) j
  have hg : (g.level a).comp (generator K a) = j := (freeEquiv (K := K) (a := a) (X := P E)).apply_symm_apply j
  refine ⟨⟨f,g,?_,?_⟩⟩
  · apply (h (P E)).injective
    exact (congrArg (g.level a).comp hf).trans hg
  · apply (freeEquiv (K := K) (a := a) (X := F K a)).injective
    exact (congrArg (f.level a).comp hg).trans hf

private theorem total0 {p q : Total 0 b} (h : p.vec = q.vec) : p = q := by
  apply closed_coords.injective
  apply Prod.ext _ h
  funext x
  change p.emb x = q.emb x
  rw [Subsingleton.elim x 0, map_zero, map_zero]

private def attach (b : ℕ) (p : I × J 0 b) : J 0 (b+1) := compose (circle b p.1) p.2

private theorem circleRange (b : ℕ) (r : ℝ) : ∃ t, circle b t = OnePoint.some (standard b r) := by
  let e := orderIsoIooNegOneOne ℝ
  let t : I := ⟨((e r).val + 1)/2, by
    have h := (e r).property
    constructor <;> linarith [h.1,h.2]⟩
  have ht : 2*t.val - 1 = (e r).val := by dsimp [t]; ring
  refine ⟨t,?_⟩
  unfold circle
  rw [dite_eq_left (ht.symm ▸ (e r).property : 2*t.val - 1 ∈ Set.Ioo (-1 : ℝ) 1)]
  have he : (⟨_,(ht.symm ▸ (e r).property : 2*t.val - 1 ∈ Set.Ioo (-1 : ℝ) 1)⟩ :
    Set.Ioo (-1 : ℝ) 1) = e r := Subtype.ext ht
  rw [he, OrderIso.symm_apply_apply]

private theorem headVec (r : ℝ) (v : V b) :
    ((standard b r).vec + (standard b r).emb v) 0 = r := by
  simp [standard, inclusion, LinearMap.isometryOfInner, EuclideanSpace.single]

private theorem tailVec (r : ℝ) (v : V b) (i : Fin b) :
    ((standard b r).vec + (standard b r).emb v) i.succ = v i := by
  simp [standard, inclusion, LinearMap.isometryOfInner, EuclideanSpace.single]

private theorem attachSurj (b : ℕ) : Function.Surjective (attach b) := by
  intro j
  cases j using OnePoint.rec with
  | infty => exact ⟨(0,∞),compose_infty _⟩
  | coe p =>
    obtain ⟨t,h⟩ := circleRange b (p.vec 0)
    let q : Total 0 b := ⟨LinearMap.isometryOfInner (0 : V 0 →ₗ[ℝ] V b) (by
      intro x y; rw [Subsingleton.elim x 0]; simp),
      WithLp.toLp 2 (fun i : Fin b => p.vec i.succ), by
        intro x; rw [Subsingleton.elim x 0]; simp⟩
    refine ⟨(t,OnePoint.some q),?_⟩
    dsimp only [attach]; rw [h]
    apply congrArg OnePoint.some
    apply total0
    ext i
    cases i using Fin.cases
    · exact headVec _ _
    · exact tailVec _ _ _

private theorem attachFiber (p q : I × J 0 b) (h : attach b p = attach b q)
    (hn : attach b p ≠ ∞) : p = q := by
  obtain ⟨s,j⟩ := p
  obtain ⟨t,k⟩ := q
  dsimp only [attach,circle] at h hn
  split at hn
  next hs =>
    rw [dite_eq_left hs] at h
    split at h
    next ht =>
      cases j using OnePoint.rec <;> cases k using OnePoint.rec <;>
        try contradiction
      rename_i p q
      have he := congrArg Total.vec (OnePoint.coe_injective h)
      let e := orderIsoIooNegOneOne ℝ
      let r := e.symm ⟨_,hs⟩
      let u := e.symm ⟨_,ht⟩
      change (standard b r).vec + (standard b r).emb p.vec =
        (standard b u).vec + (standard b u).emb q.vec at he
      have hr : r = u := by
        have hz := congrArg (fun v : V (b+1) => v 0) he
        dsimp only at hz
        rwa [headVec,headVec] at hz
      have ht' : s = t := by
        have hz : 2*s.val - 1 = 2*t.val - 1 :=
          congrArg Subtype.val (e.symm.injective hr)
        exact Subtype.ext (by linarith)
      have hp : p = q := by
        apply total0
        ext i
        have hz := congrArg (fun v : V (b+1) => v i.succ) he
        dsimp only at hz
        rwa [tailVec,tailVec] at hz
      rw [ht',hp]
    next => rw [infty_compose] at h; contradiction
  next => rw [infty_compose] at hn; contradiction

abbrev R (K : Spaces.Objects.{u}) := restrict (F K 0)

private theorem descent {A : Type} [TopologicalSpace A] [CompactSpace A]
    (q : A → J 0 b) (hc : Continuous q) (hs : Function.Surjective q)
    (hf : ∀ p r, q p = q r → q p ≠ ∞ → p = r)
    {Y : BasedSpace.{u}} (g : A × K.val → Y) (hg : Continuous g)
    (hb : ∀ p x, q p = ∞ ∨ x = K.val.point → g (p,x) = Y.point) :
    ∃ f : BasedMap ((R K).obj.stage b) Y, ∀ p x, f (cell K (q p) x) = g (p,x) := by
  choose s he using hs
  let k : ULift.{u} (J 0 b) × K.val → Y := fun p => g (s p.1.down,p.2)
  have hk (p : ULift.{u} (J 0 b) × K.val) (h : p.1 = ⟨∞⟩ ∨ p.2 = K.val.point) :
      k p = Y.point := hb _ _ (h.imp_left fun e => (he _).trans (congrArg ULift.down e))
  let f : (R K).obj.stage b → Y :=
    Quot.lift k (fun p r h => (hk p h.1).trans (hk r h.2).symm)
  have eq (p : A) (x : K.val) : f (cell K (q p) x) = g (p,x) := by
    change g (s (q p),x) = _
    by_cases h : q p = ∞
    · exact (hb _ _ (.inl ((he _).trans h))).trans (hb _ _ (.inl h)).symm
    · rw [← hf p (s (q p)) (he _).symm h]
  refine ⟨⟨⟨f,?_⟩,hk _ (.inl rfl)⟩,eq⟩
  have hp : IsProperMap (Prod.map q (id : K.val → K.val)) :=
    hc.isProperMap.prodMap isProperMap_id
  have hq := hp.isClosedMap.isQuotientMap hp.continuous (fun p => ⟨(s p.1,p.2),Prod.ext (he _) rfl⟩)
  apply (cellQ K).continuous_iff.mpr
  apply hq.continuous_iff.mpr
  exact hg.congr fun p => (eq p.1 p.2).symm

private theorem jzero (j : J 0 0) : j = ∞ ∨ j = unit 0 := by
  cases j using OnePoint.rec with
  | infty => exact .inl rfl
  | coe p => exact .inr (congrArg OnePoint.some (total0 (Subsingleton.elim _ _)))

private theorem start (f : BasedMap K.val (E.obj.stage 0)) :
    ∃ l : BasedMap ((R K).obj.stage 0) (E.obj.stage 0), ∀ x, l (gen 0 K x) = f x := by
  classical
  let : Finite (J 0 0) := Set.finite_univ_iff.mp (by
    apply (Set.finite_singleton (unit 0) |>.insert ∞).subset
    intro j _
    exact jzero j)
  let : DiscreteTopology (J 0 0) := inferInstance
  let v : J 0 0 → C(K.val,E.obj.stage 0) :=
    fun j => if j = ∞ then ContinuousMap.const _ (E.obj.stage 0).point else f.hom
  have hc : Continuous (fun p : J 0 0 × K.val => v p.1 p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply ((v p.1).continuous.comp (continuous_snd (X := J 0 0))).continuousAt.congr
    filter_upwards [continuous_fst.continuousAt (isOpen_discrete {p.1} |>.mem_nhds
      (show p.1 ∈ ({p.1} : Set (J 0 0)) from rfl))] with z hz
    change z.1 = p.1 at hz
    rw [hz]
    rfl
  obtain ⟨l,hl⟩ := descent (K := K) (b := 0) id continuous_id Function.surjective_id
    (fun _ _ h _ => h) (Y := E.obj.stage 0) _ hc (by
      intro j x h
      rcases h with h|h
      · change j = ∞ at h; simp [v,h]
      · by_cases hj : j = ∞ <;> simp [v,hj,h])
  refine ⟨l,fun x => (hl (unit 0) x).trans ?_⟩
  simp [v,unit]

private theorem step (l : BasedMap ((R K).obj.stage b) (E.obj.stage b)) :
    ∃ k : BasedMap ((R K).obj.stage (b+1)) (E.obj.stage (b+1)),
      ∀ t x, k ((R K).obj.structureMap b (suspMk _ t x)) =
        E.obj.structureMap b (suspMk _ t (l x)) := by
  let G : (I × J 0 b) × K.val → E.obj.stage (b+1) := fun p =>
    E.obj.structureMap b (suspMk _ p.1.1 (l (cell K p.1.2 p.2)))
  have hc : Continuous G := (E.obj.structureMap b).hom.continuous.comp
    ((continuous_suspMk _).comp (continuous_fst.fst.prodMk
      (l.hom.continuous.comp ((cellQ K).continuous.comp (continuous_fst.snd.prodMk continuous_snd)))))
  have hb (p : I × J 0 b) (x : K.val) (h : attach b p = ∞ ∨ x = K.val.point) :
      G (p,x) = (E.obj.stage (b+1)).point := by
    suffices p.1 = 0 ∨ p.1 = 1 ∨ cell K p.2 x = ((R K).obj.stage b).point by
      exact (congrArg (E.obj.structureMap b) (suspMk_eq_point (t := p.1)
        (x := l (cell K p.2 x)) (this.imp_right fun h => h.imp_right fun e =>
          (congrArg l e).trans l.point_eq))).trans (E.obj.structureMap b).point_eq
    rcases h with h|h
    · obtain ⟨t,j⟩ := p
      cases j using OnePoint.rec with
      | infty => exact .inr (.inr (cellBase K _ _ (.inl rfl)))
      | coe j =>
        dsimp only [attach,circle] at h
        split at h
        · contradiction
        next ht =>
          have ht' := t.property
          change t = 0 ∨ t = 1 ∨ _
          by_cases h0 : t.val = 0
          · exact .inl (Subtype.ext h0)
          right; left; apply Subtype.ext
          change t.val = 1
          simp only [Set.mem_Ioo] at ht
          by_contra ne
          exact ht ⟨by linarith [lt_of_le_of_ne ht'.1 (Ne.symm h0)],by linarith [lt_of_le_of_ne ht'.2 ne]⟩
    · exact .inr (.inr (cellBase K _ _ (.inr h)))
  obtain ⟨k,hk⟩ := descent (K := K) (attach b)
    (compC.comp (((continuous_circle b).comp continuous_fst).prodMk continuous_snd))
    (attachSurj b) attachFiber (Y := E.obj.stage (b+1)) G hc hb
  refine ⟨k,?_⟩
  intro t x
  obtain ⟨⟨j,y⟩,rfl⟩ := (cellQ K).surjective x
  exact hk (t,j) y

private def extendLevel (f : BasedMap K.val (E.obj.stage 0)) :
    ∀ n, BasedMap ((R K).obj.stage n) (E.obj.stage n)
  | 0 => (start (E := E) f).choose
  | n+1 => (step (E := E) (b := n) (extendLevel f n)).choose

theorem restrictedFree (K : Spaces.Objects.{u}) : SeqFree (R K) 0 K (generator K 0) := by
  intro E
  constructor
  · intro f g h
    apply ObjectProperty.hom_ext _
    apply SpectrumMap.ext
    intro n
    induction n with
    | zero =>
      intro x
      obtain ⟨⟨j,y⟩,rfl⟩ := (cellQ K).surjective x
      rcases jzero j with rfl|rfl
      · change f.hom.level 0 (cell K (∞ : J 0 0) y) = g.hom.level 0 (cell K (∞ : J 0 0) y)
        rw [cellBase K _ _ (.inl rfl)]
        exact (f.hom.level 0).point_eq.trans (g.hom.level 0).point_eq.symm
      · exact congrArg (fun k : BasedMap K.val (E.obj.stage 0) => k y) h
    | succ n ih =>
      intro x
      obtain ⟨⟨j,y⟩,rfl⟩ := (cellQ K).surjective x
      obtain ⟨⟨t,k⟩,rfl⟩ := attachSurj n j
      exact (f.hom.commute n t (cell K k y)).trans
        ((congrArg (fun z => E.obj.structureMap n (suspMk _ t z)) (ih _)).trans
          (g.hom.commute n t (cell K k y)).symm)
  · intro f
    refine ⟨ObjectProperty.homMk ⟨extendLevel (E := E) f,?_⟩,?_⟩
    · intro n t x
      rw [extendLevel]
      exact (step (E := E) (b := n) _).choose_spec t x
    · apply BasedMap.ext
      intro x
      change extendLevel (E := E) f 0 (gen 0 K x) = _
      rw [extendLevel]
      exact (start (E := E) f).choose_spec x

theorem suspensionIso (K : Spaces.Objects.{u}) : Nonempty (S K ≅ R K) := by
  obtain ⟨f,hf⟩ := (seqZero K (R K)).surjective (generator K 0)
  obtain ⟨g,hg⟩ := (restrictedFree K (S K)).surjective (BasedMap.id _)
  refine ⟨⟨f,g,?_,?_⟩⟩
  · apply (seqZero K (S K)).injective
    exact (congrArg (g.hom.level 0).comp hf).trans hg
  · apply (restrictedFree K (R K)).injective
    exact (congrArg (f.hom.level 0).comp hg).trans hf

theorem comparison : EnrichedSpec.comparison.{u} :=
  ⟨fun m K => ⟨seqExists m K, fun E _ hi => ⟨prolongSpec E,freeSpec K m,proFree hi⟩⟩,
    fun K => ⟨freeSpec K 0,suspensionIso K⟩⟩

/- Package the canonical hom equivalences, checking naturality in both variables. -/
def prolongFunctor : Seq.{u} ⥤ OrthogonalSpectrum.{u} where
  obj := P
  map {D E} f := show Map (P D) (P E) from ⟨prolongMap f, by
    intro m n j z
    obtain ⟨⟨i,k,y⟩,rfl⟩ := inject_surjective D m z
    rfl⟩
  map_id D := by
    apply Map.ext; funext n; apply BasedMap.ext; intro z
    obtain ⟨⟨i,k,y⟩,rfl⟩ := inject_surjective D n z
    rfl
  map_comp {D E B} f g := by
    apply Map.ext; funext n; apply BasedMap.ext; intro z
    obtain ⟨⟨i,k,y⟩,rfl⟩ := inject_surjective D n z
    rfl

def kanAdjunction : prolongFunctor.{u} ⊣ restriction :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun D Y => kanEquiv (E := D) (X := Y)
    homEquiv_naturality_left_symm := by
      intro D E Y f g
      apply Map.ext; funext n; apply BasedMap.ext; intro z
      obtain ⟨⟨i,k,y⟩,rfl⟩ := inject_surjective D n z
      rfl
    homEquiv_naturality_right := by intros; rfl }

scoped instance : Category Spaces.Objects.{u} where
  Hom K L := BasedMap K.val L.val
  id K := BasedMap.id K.val
  comp f g := g.comp f

def evaluate (m : ℕ) : OrthogonalSpectrum.{u} ⥤ Spaces.Objects.{u} where
  obj X := ⟨X.val.level m,X.property.convenient m⟩
  map f := f.level m
  map_id _ := rfl
  map_comp _ _ := rfl

def freeFunctor (m : ℕ) : Spaces.Objects.{u} ⥤ OrthogonalSpectrum.{u} where
  obj K := F K m
  map {K L} f := show Map (F K m) (F L m) from {
    level := fun n => ⟨⟨freeMap m (K := K) (L := L) f n, by
      apply (cellQ K).continuous_iff.mpr
      exact (cellQ L).continuous.comp (continuous_fst.prodMk
        ((show BasedMap K.val L.val from f).hom.continuous.comp continuous_snd))⟩,
      cellBase L (∞ : J m n) _ (.inl rfl)⟩
    natural := by
      intro i j k z
      obtain ⟨⟨r,y⟩,rfl⟩ := (cellQ K).surjective z
      rfl }
  map_id K := by
    apply Map.ext; funext n; apply BasedMap.ext; intro z
    obtain ⟨⟨r,y⟩,rfl⟩ := (cellQ K).surjective z
    rfl
  map_comp {K L D} f g := by
    apply Map.ext; funext n; apply BasedMap.ext; intro z
    obtain ⟨⟨r,y⟩,rfl⟩ := (cellQ K).surjective z
    rfl

def freeAdjunction (m : ℕ) : freeFunctor.{u} m ⊣ evaluate m :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun K Y => freeEquiv (K := K) (a := m) (X := Y)
    homEquiv_naturality_left_symm := by
      intro K L Y f g
      apply Map.ext; funext n; apply BasedMap.ext; intro z
      obtain ⟨⟨r,y⟩,rfl⟩ := (cellQ K).surjective z
      rfl
    homEquiv_naturality_right := by intros; rfl }

theorem freeFamily {L : Spaces.Objects.{u}} (m : ℕ) (T : CompHaus.{u})
    (f : T → BasedMap K.val L.val) (h : Continuous (fun p : T × K.val => f p.1 p.2)) :
    family (X := F K m) (Y := F L m) T
      (fun t => (freeFunctor m).map (show K ⟶ L from f t)) := by
  intro n
  apply (cellQ K).continuous_lift_prod_right
  exact (cellQ L).continuous.comp (continuous_snd.fst.prodMk
    (h.comp (continuous_fst.prodMk continuous_snd.snd)))

theorem prolongFamily {D : Seq.{u}} (T : CompHaus.{u}) (f : T → (D ⟶ E))
    (h : seqFamily T f) :
    family (X := P D) (Y := P E) T (fun t => prolongFunctor.map (f t)) := by
  intro n
  apply param D
  intro i
  exact (injC E i n).comp (continuous_snd.fst.prodMk
    ((h i).comp (continuous_fst.prodMk continuous_snd.snd)))

theorem freeZero (m : ℕ) (K L : Spaces.Objects.{u}) (n : ℕ) (z : (F K m).val.level n) :
    freeMap m (K := K) (L := L) (BasedMap.const _ _) n z = ((F L m).val.level n).point := by
  obtain ⟨⟨r,y⟩,rfl⟩ := (cellQ K).surjective z
  exact cellBase L r _ (.inr rfl)

theorem prolongZero {D : Seq.{u}} (f : D ⟶ E)
    (h : ∀ i x, f.hom.level i x = (E.obj.stage i).point) (n : ℕ) (z : (P D).val.level n) :
    prolongMap f n z = ((P E).val.level n).point := by
  obtain ⟨⟨i,r,y⟩,rfl⟩ := inject_surjective D n z
  exact injBase E ⟨i,r,f.hom.level i y⟩ (.inr (h i y))

end IndexGeometry.TOP05.Enriched

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PTCollapse_DisjointSum
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.PTCollapse.DisjointSum

open JointGeometry.PTCollapse.Specs JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open JointGeometry.Smooth JointGeometry.UniversalBundle
open _root_.Specs.JointGeometry.GEO13_Bordism
open _root_.Specs.JointGeometry.GEO13_Tube
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.EuclideanTubularData (NormalTotal normalAddition)
open Set Topology CategoryTheory Limits Matrix
open scoped unitInterval ContDiff

noncomputable section

open private cylinderManifold cylinderEndsDiffeomorph twoCopiesDiffeomorph
  hasBordism_changeEnds finiteDiffeomorph_refl finiteDiffeomorph_trans finiteDiffeomorph_symm
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

private theorem cylinderComparison {d n m : ℕ} (E : Embedded d n) (F : Embedded d m)
    (e : (onePiece E.manifold).Diffeomorph (onePiece F.manifold)) :
    HasBordism d (onePiece E.manifold) (onePiece F.manifold) := by
  let : CompactSpace E.carrier := isCompact_iff_compactSpace.mp E.compact
  let P := cylinderManifold E.manifold
  obtain ⟨T, hs, ht⟩ := JointGeometry.Smooth.boundaryAtlasExists P
  have h : HasBordism d (onePiece E.manifold) (onePiece E.manifold) :=
    ⟨_, inferInstance, .halfSpace, P, inferInstance, T, hs, ht,
      ⟨finiteDiffeomorph_trans (finiteDiffeomorph_symm (cylinderEndsDiffeomorph ht))
        (twoCopiesDiffeomorph E.manifold)⟩⟩
  exact hasBordism_changeEnds h (finiteDiffeomorph_refl _) e

private theorem cast_juxtaposition {a b : ℕ} [Nonempty (Fin b)] {X Y : BasedSpace.{0}}
    (hd : a = b) (hX : X = Y) (i : Fin a) (f g : CubicalLoop a X) :
    let castPi := cast (by rw [hd, hX] :
      Additive (HomotopyGroup.Pi a X X.point) = Additive (HomotopyGroup.Pi b Y Y.point))
    castPi (Additive.ofMul (Quotient.mk'' (GenLoop.transAt i f g))) =
      castPi (Additive.ofMul (Quotient.mk'' g)) + castPi (Additive.ofMul (Quotient.mk'' f)) := by
  cases hd
  cases hX
  exact (HomotopyGroup.mul_spec (i := i) (p := g) (q := f)).symm

private theorem stableClass_juxtaposition {d n : ℕ} (maps : StructureMaps)
    (hn : tailStart (d : ℤ) ≤ n) (i : Fin (d + n))
    (f g : CubicalLoop (d + n) (thomStage n)) :
    stableClass maps hn (GenLoop.transAt i f g) = stableClass maps hn f + stableClass maps hn g := by
  let k := n - tailStart (d : ℤ)
  have hstage : tailStart (d : ℤ) + k = n := by dsimp [k]; omega
  have hdegree : excessDegree (d : ℤ) + k + 2 = d + n := by
    have h := tail_degree (d : ℤ) k
    rw [hstage] at h
    omega
  unfold stableClass
  simp only [eq_mpr_eq_cast, cast_cast]
  rw [cast_juxtaposition hdegree.symm (congrArg thomStage hstage.symm) i f g]
  exact (map_add (colimit.ι (stablePiDiagram (thomSpectrum maps) (d : ℤ)) k).hom _ _).trans
    (add_comm _ _)

private abbrev clip : ℝ → I := Set.projIcc 0 1 zero_le_one

/-- Stretch the coordinates transverse to the cutting axis, retaining both
ends of each interval. The clipping extends the stretch over the outer collar. -/
private def stretch {q : ℕ} (i : Fin q) (t : I) (x : Fin q → I) (j : Fin q) : I :=
  if j = i then x j else clip ((1 + (t : ℝ)) * (x j : ℝ) - (t : ℝ) / 2)

private theorem continuous_stretch {q : ℕ} (i : Fin q) :
    Continuous (fun p : I × (Fin q → I) => stretch i p.1 p.2) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp only [stretch, ite_eq_left h]
    exact (continuous_apply j).comp continuous_snd
  · simp only [stretch, ite_eq_right h]
    apply continuous_projIcc.comp
    fun_prop

private theorem stretch_zero {q : ℕ} (i : Fin q) (x : Fin q → I) : stretch i 0 x = x := by
  funext j
  by_cases h : j = i
  · simp [stretch, h]
  · simp [stretch, h]

private theorem stretch_boundary {q : ℕ} (i : Fin q) (t : I) {x : Fin q → I}
    (hx : x ∈ Cube.boundary (Fin q)) : stretch i t x ∈ Cube.boundary (Fin q) := by
  obtain ⟨j, hj⟩ := hx
  have ht : 0 ≤ (t : ℝ) := t.2.1
  refine ⟨j, ?_⟩
  by_cases h : j = i
  · simpa only [stretch, ite_eq_left h] using hj
  · rcases hj with hj | hj
    · left
      rw [stretch, ite_eq_right h, hj]
      change clip ((1 + (t : ℝ)) * 0 - (t : ℝ) / 2) = 0
      exact Set.projIcc_of_le_left zero_le_one (by linarith)
    · right
      rw [stretch, ite_eq_right h, hj]
      change clip ((1 + (t : ℝ)) * 1 - (t : ℝ) / 2) = 1
      exact Set.projIcc_of_right_le zero_le_one (by linarith)

private theorem homotopic_stretch {q : ℕ} {Y : BasedSpace.{0}}
    (i : Fin q) (f g : CubicalLoop q Y)
    (h : ∀ x, g x = f (stretch i 1 x)) : GenLoop.Homotopic f g := by
  refine ⟨{ toFun := fun p => f (stretch i p.1 p.2)
            continuous_toFun := f.val.continuous.comp (continuous_stretch i)
            map_zero_left := fun x => congrArg f (stretch_zero i x)
            map_one_left := fun x => (h x).symm
            prop' := ?_ }⟩
  intro t x hx
  change f (stretch i t x) = f x
  rw [GenLoop.boundary f _ (stretch_boundary i t hx), GenLoop.boundary f _ hx]


open private sigmaManifold sigmaChart sigmaChart_mem sigmaChart_source_same sigmaChart_apply
  ordinaryPieces relabelDiffeomorph
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup
open private embeddedImage onePieceDiffeomorph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
open SmoothManifolds (manifoldContDiffAt_iff_oneChart manifoldContDiff_comp manifoldContDiff_of_le)
open SmoothManifolds.FiniteRegularity (coordinateDerivative_eq chartDerivative_comp)
open SmoothManifolds.FiniteRegularityData (chartDerivative)
open SmoothManifolds.EuclideanTubular (ambientTangent_eq_chart ambientTangent_finrank)

variable {d n : ℕ}

private theorem smooth_translate (E F : Embedded d n) (v : Euclidean (d + n)) :
    IsSmoothMap E.ambient F.ambient (fun x => x + v) := by
  intro x
  exact (manifoldContDiffAt_iff_oneChart ⊤ _ _ E.ambient.smoothStructure.property.1
    F.ambient.smoothStructure.property.1 _ x).mpr
    ⟨(continuous_id.add continuous_const).continuousAt, euclideanChart _, E.standard,
      euclideanChart _, F.standard, mem_univ _, mem_univ _,
      univ, isOpen_univ, mem_univ _, fun y => y + v,
      (contDiff_id.add contDiff_const).contDiffOn, Filter.EventuallyEq.rfl⟩

private theorem normalFiber_translate {E F : Embedded d n}
    (p : E.carrier → F.carrier) (hp : IsSmoothMap E.manifold F.manifold p)
    (v : Euclidean (d + n)) (he : ∀ x, (p x).val = x.val + v) (x : E.carrier) :
    JointGeometry.Smooth.normalFiber F.manifold Subtype.val (p x) =
      JointGeometry.Smooth.normalFiber E.manifold Subtype.val x := by
  obtain ⟨a, ha, hxa⟩ := E.manifold.smoothStructure.property.1.1 x
  obtain ⟨b, hb, hxb⟩ := F.manifold.smoothStructure.property.1.1 (p x)
  let c := euclideanChart (d + n)
  let D := chartDerivative a c (Subtype.val : E.carrier → _) x
  let D' := chartDerivative b c (Subtype.val : F.carrier → _) (p x)
  have hcomp₁ : chartDerivative a c (Subtype.val ∘ p : E.carrier → _) x =
      D'.comp (chartDerivative a b p x) :=
    chartDerivative_comp ⊤ le_top a b c p Subtype.val x hxa (hp x).1
      ((hp x).2 _ ha _ hb hxa hxb)
      ((F.embedding.1 (p x)).2 _ hb _ F.standard hxb (mem_univ _))
  let trans : Euclidean (d + n) → Euclidean (d + n) := fun y => y + v
  have htrans : chartDerivative c c trans x.val = ContinuousLinearMap.id ℝ _ :=
    coordinateDerivative_eq _ _ _ (mem_univ _) _
      ⟨trans, (hasFDerivAt_id x.val).add_const v, Filter.EventuallyEq.rfl⟩
  have hcomp₂ : chartDerivative a c (trans ∘ (Subtype.val : E.carrier → _)) x = D := by
    rw [chartDerivative_comp ⊤ le_top a c c Subtype.val trans x hxa continuous_subtype_val.continuousAt
      ((E.embedding.1 x).2 _ ha _ E.standard hxa (mem_univ _))
      ((smooth_translate E F v x.val).2 _ E.standard _ F.standard (mem_univ _) (mem_univ _)),
      htrans, ContinuousLinearMap.id_comp]
  have hcomp : D = D'.comp (chartDerivative a b p x) := by
    rw [← hcomp₁, ← hcomp₂]
    exact congrArg (fun f => chartDerivative a c f x) (funext he).symm
  have hE : ambientTangent E.manifold Subtype.val x = LinearMap.range D.toLinearMap :=
    ambientTangent_eq_chart E.manifold Subtype.val E.ambient E.standard E.embedding.1 x a ha hxa
  have hF : ambientTangent F.manifold Subtype.val (p x) = LinearMap.range D'.toLinearMap :=
    ambientTangent_eq_chart F.manifold Subtype.val F.ambient F.standard F.embedding.1 _ b hb hxb
  change SmoothManifolds.EuclideanTubularData.dotOrthogonal (ambientTangent F.manifold Subtype.val (p x)) =
    SmoothManifolds.EuclideanTubularData.dotOrthogonal (ambientTangent E.manifold Subtype.val x)
  congr 1
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [hE, hF, hcomp]
    exact LinearMap.range_comp_le_range _ _
  · change Module.finrank ℝ (SmoothManifolds.EuclideanTubularData.ambientTangent F.manifold Subtype.val (p x)) ≤
      Module.finrank ℝ (SmoothManifolds.EuclideanTubularData.ambientTangent E.manifold Subtype.val x)
    rw [ambientTangent_finrank F.manifold Subtype.val F.ambient F.standard F.embedding,
      ambientTangent_finrank E.manifold Subtype.val E.ambient E.standard E.embedding]

private theorem sigmaInclusion_smooth {r : ℕ} {X : Fin r → Type}
    [∀ i, TopologicalSpace (X i)] (S : ∀ i, Manifold d .euclidean (X i)) (i : Fin r) :
    IsSmoothMap (S i) (sigmaManifold S) (Sigma.mk i) := by
  intro x
  obtain ⟨a, ha, hxa⟩ := (S i).smoothStructure.property.1.1 x
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ (S i).smoothStructure.property.1
    (sigmaManifold S).smoothStructure.property.1 _ _).mpr
  refine ⟨continuous_sigmaMk.continuousAt, a, ha, sigmaChart i a, sigmaChart_mem S ha, hxa,
    sigmaChart_source_same.mpr hxa, univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
  exact Filter.Eventually.of_forall fun y => congrArg Subtype.val (sigmaChart_apply a y).symm

private def sigmaDiffeomorph {r : ℕ} {X : Fin r → Type} [∀ i, TopologicalSpace (X i)]
    (S : ∀ i, Manifold d .euclidean (X i)) :
    (ordinaryPieces S).Diffeomorph (onePiece (sigmaManifold S)) := by
  let e : (ordinaryPieces S).Carrier ≃ (onePiece (sigmaManifold S)).Carrier :=
    ⟨fun p => ⟨(0 : Fin 1), p⟩, fun p => p.2, fun _ => rfl, by
      rintro ⟨i, p⟩
      have h : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst i
      rfl⟩
  refine ⟨e, fun i x => ⟨(0 : Fin 1), Sigma.mk i, sigmaInclusion_smooth S i x, Filter.EventuallyEq.rfl⟩, ?_⟩
  intro _ z
  change (Σ i, X i) at z
  obtain ⟨i, x⟩ := z
  let : Nonempty (X i) := ⟨x⟩
  let h : IsOpenEmbedding (Sigma.mk i : X i → Σ j, X j) := IsOpenEmbedding.sigmaMk
  let g := (h.toOpenPartialHomeomorph _).symm
  have hg : g ⟨i, x⟩ = x := h.toOpenPartialHomeomorph_left_inv
  have ht : (⟨i, x⟩ : Σ j, X j) ∈ (h.toOpenPartialHomeomorph _).target := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self x
  have hn : ∀ᶠ z in 𝓝 (⟨i, x⟩ : Σ j, X j), Sigma.mk i (g z) = z :=
    Filter.mem_of_superset ((h.toOpenPartialHomeomorph _).open_target.mem_nhds ht)
      (fun _ hz => (h.toOpenPartialHomeomorph _).right_inv hz)
  refine ⟨i, g, ?_, hn.mono fun z hz => hz.symm⟩
  obtain ⟨a, ha, hxa⟩ := (S i).smoothStructure.property.1.1 x
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ (sigmaManifold S).smoothStructure.property.1
    (S i).smoothStructure.property.1 _ _).mpr
  refine ⟨(h.toOpenPartialHomeomorph _).continuousAt_symm ht, sigmaChart i a,
    sigmaChart_mem S ha, a, ha, sigmaChart_source_same.mpr hxa, hg.symm ▸ hxa,
    univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
  filter_upwards [hn] with z hz
  exact congrArg Subtype.val ((congrArg (sigmaChart i a) hz.symm).trans (sigmaChart_apply a _))

/-- Realize the union of separated translates in the original ambient dimension. -/
private theorem translatedUnion {r : ℕ} (A : Fin r → Embedded d n) (T : Embedded d n)
    (v : Fin r → Euclidean (d + n))
    (hsep : ∀ i j (x : (A i).carrier) (y : (A j).carrier),
      x.val + v i = y.val + v j → i = j) :
    ∃ (H : Embedded d n) (p : ∀ i, (A i).carrier → H.carrier),
      Nonempty ((ordinaryPieces (fun i => (A i).manifold)).Diffeomorph (onePiece H.manifold)) ∧
      (∀ x : H.carrier, ∃ i y, p i y = x) ∧
      (∀ i x, (p i x).val = x.val + v i) ∧
      ∀ i x, JointGeometry.Smooth.normalFiber H.manifold Subtype.val (p i x) =
        JointGeometry.Smooth.normalFiber (A i).manifold Subtype.val x := by
  let S := sigmaManifold (fun i => (A i).manifold)
  let j (x : Σ i, (A i).carrier) := x.2.val + v x.1
  let (i : Fin r) : CompactSpace (A i).carrier := isCompact_iff_compactSpace.mp (A i).compact
  have hcont : Continuous j :=
    continuous_sigma fun i => (continuous_subtype_val.add
      (continuous_const : Continuous (fun _ : (A i).carrier => v i)))
  have hinj : Function.Injective j := by
    rintro ⟨i, x⟩ ⟨l, y⟩ h
    obtain rfl := hsep i l x y h
    exact congrArg (Sigma.mk i) (Subtype.ext (add_right_cancel h))
  have hEmb : IsEmbedding j := (hcont.isClosedEmbedding hinj).isEmbedding
  have hs : IsSmoothMap S T.ambient j := by
    rintro ⟨i, x⟩
    let B := A i
    obtain ⟨a, ha, hx⟩ := B.manifold.smoothStructure.property.1.1 x
    have hh := manifoldContDiff_comp ⊤ _ _ _ B.ambient.smoothStructure.property.1.1
      (Subtype.val : B.carrier → _) (fun z => z + v i) B.embedding.1 (smooth_translate B T (v i))
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      T.ambient.smoothStructure.property.1 _ _).mpr
    refine ⟨hcont.continuousAt, sigmaChart i a, sigmaChart_mem _ ha, euclideanChart _, T.standard,
      sigmaChart_source_same.mpr hx, mem_univ _, ?_⟩
    obtain ⟨O, ho, hp, f, hf, he⟩ := (hh x).2 a ha _ T.standard hx (mem_univ _)
    refine ⟨O, ho, ?_, f, hf, ?_⟩
    · simpa only [sigmaChart_apply] using hp
    · have hMk : IsOpenEmbedding (@Sigma.mk (Fin r) (fun l => ↥(A l).carrier) i) :=
        IsOpenEmbedding.sigmaMk
      have hmap : Filter.map (Sigma.mk i) (𝓝 x) = 𝓝 (⟨i, x⟩ : Σ j, (A j).carrier) :=
        hMk.map_nhds_eq x
      rw [← hmap]
      change ∀ᶠ y : (A i).carrier in 𝓝 x,
        f ((sigmaChart (M := fun l => (A l).carrier) i a ⟨i, y⟩).val) =
          (euclideanChart _ (j ⟨i, y⟩)).val
      filter_upwards [he] with y hy
      rw [sigmaChart_apply]
      exact hy
  have hi : SmoothManifolds.MapClassData.IsImmersion S T.ambient j := by
    rintro ⟨i, x⟩
    let B := A i
    obtain ⟨a, ha, hx⟩ := B.manifold.smoothStructure.property.1.1 x
    let b := sigmaChart (M := fun i => (A i).carrier) i a
    let c := euclideanChart (d + n)
    have hbx : (⟨i, x⟩ : Σ i, (A i).carrier) ∈ b.source := sigmaChart_source_same.mpr hx
    apply (SmoothManifolds.MapClasses.chart_invariants S T.ambient j
      (manifoldContDiff_of_le ⊤ 1 _ _ j le_top hs) _ b c
      (sigmaChart_mem _ ha) T.standard hbx (mem_univ _)).2.1.mpr
    have hlocal := (hs ⟨i, x⟩).2 b (sigmaChart_mem _ ha) c T.standard hbx (mem_univ _)
    let mk := @Sigma.mk (Fin r) (fun l => ↥(A l).carrier) i
    have hMk := sigmaInclusion_smooth (fun i => (A i).manifold) i
    have hcomp := chartDerivative_comp ⊤ le_top a b c mk j x hx
      (hMk x).1 ((hMk x).2 a ha b (sigmaChart_mem _ ha) hx hbx) hlocal
    have horig := (SmoothManifolds.MapClasses.chart_invariants B.manifold B.ambient Subtype.val
      (manifoldContDiff_of_le ⊤ 1 _ _ Subtype.val le_top B.embedding.1) x a c ha B.standard hx
      (mem_univ _)).2.1.mp (B.embedding.2.2.1 x)
    have htrans : chartDerivative c c (fun y => y + v i) x.val = ContinuousLinearMap.id ℝ _ :=
      coordinateDerivative_eq _ _ _ (mem_univ _) _
        ⟨_, (hasFDerivAt_id x.val).add_const (v i), Filter.EventuallyEq.rfl⟩
    have hcomp' := chartDerivative_comp ⊤ le_top a c c Subtype.val (fun y => y + v i) x hx
      continuous_subtype_val.continuousAt ((B.embedding.1 x).2 a ha c B.standard hx (mem_univ _))
      ((smooth_translate B T (v i) x.val).2 c B.standard c T.standard (mem_univ _) (mem_univ _))
    rw [htrans, ContinuousLinearMap.id_comp] at hcomp'
    rw [← hcomp'] at horig
    change Function.Injective (chartDerivative a c (j ∘ mk) x) at horig
    rw [hcomp] at horig
    have hMkInj : Function.Injective (chartDerivative a b mk x) := fun y z e =>
      horig (congrArg (chartDerivative b c j ⟨i, x⟩) e)
    have hsurj : Function.Surjective (chartDerivative a b mk x) :=
      (chartDerivative a b mk x).toLinearMap.injective_iff_surjective.mp hMkInj
    intro y z he
    obtain ⟨y', rfl⟩ := hsurj y
    obtain ⟨z', rfl⟩ := hsurj z
    exact congrArg (chartDerivative a b mk x) (horig he)
  obtain ⟨H, e, _, he⟩ := embeddedImage S T.ambient T.standard j
    ⟨hs, hinj, hi, ⟨hEmb.toHomeomorph, fun _ => rfl⟩⟩
  let p (i : Fin r) (x : (A i).carrier) := e.toEquiv ⟨i, x⟩
  refine ⟨H, p, ⟨finiteDiffeomorph_trans (sigmaDiffeomorph _) (onePieceDiffeomorph e)⟩,
    ?_, fun i x => he ⟨i, x⟩, ?_⟩
  · intro x
    obtain ⟨⟨i, y⟩, h⟩ := e.toEquiv.surjective x
    exact ⟨i, y, h⟩
  · intro i x
    exact normalFiber_translate (p i) (manifoldContDiff_comp ⊤ _ _ _
      S.smoothStructure.property.1.1 _ _ (sigmaInclusion_smooth (fun i => (A i).manifold) i) e.contDiff_toFun)
      (v i) (fun y => he ⟨i, y⟩) x

private def offset {q : ℕ} (i : Fin q) (L : ℝ) (s : Fin 2) : Euclidean q :=
  fun j => if j = i then (if s = 0 then -L else L) else 0

private def halfCoordinates {q : ℕ} (i : Fin q) (s : Fin 2)
    (x : Fin q → I) (j : Fin q) : I :=
  clip (2 * (x j : ℝ) - (if j = i then (if s = 0 then 0 else 1) else 1 / 2))

private theorem clip_affine_eq {L a y : ℝ} (hL : 0 < L) (ha : |a| < L) :
    L * (2 * (clip y : ℝ) - 1) = a ↔ L * (2 * y - 1) = a := by
  have ⟨hl, hu⟩ := abs_lt.mp ha
  by_cases hy₀ : y < 0
  · have hc : clip y = 0 := Set.projIcc_of_le_left zero_le_one hy₀.le
    rw [hc]
    have he := mul_neg_of_pos_of_neg hL hy₀
    change L * (2 * 0 - 1) = a ↔ _
    constructor <;> intro h <;> nlinarith
  by_cases hy₁ : 1 < y
  · have hc : clip y = 1 := Set.projIcc_of_right_le zero_le_one hy₁.le
    rw [hc]
    have he := mul_lt_mul_of_pos_left hy₁ hL
    change L * (2 * 1 - 1) = a ↔ _
    constructor <;> intro h <;> nlinarith
  have hp : clip y = ⟨y, le_of_not_gt hy₀, le_of_not_gt hy₁⟩ :=
    Set.projIcc_of_mem zero_le_one ⟨le_of_not_gt hy₀, le_of_not_gt hy₁⟩
  rw [hp]

private theorem cubePoint_half {q : ℕ} (i : Fin q) (s : Fin 2) {L : ℝ} (hL : 0 < L)
    (x : Fin q → I) (a : Euclidean q) (ha : ∀ j, |a j| < L) :
    cubePoint L (halfCoordinates i s x) = a ↔ cubePoint (2 * L) x = a + offset i L s := by
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro j
  unfold cubePoint halfCoordinates
  rw [clip_affine_eq hL (ha j)]
  change _ ↔ _ = a j + offset i L s j
  by_cases hj : j = i <;> by_cases hs : s = 0 <;>
    simp only [offset, hj, hs, ite_true, ite_false] <;> constructor <;> intro h <;> linarith

private theorem juxtaposition_stretch {q : ℕ} {Y : BasedSpace.{0}}
    (i : Fin q) (f : Fin 2 → CubicalLoop q Y) (x : Fin q → I) :
    GenLoop.transAt i (f 0) (f 1) (stretch i 1 x) =
      f (if (x i : ℝ) ≤ 1 / 2 then 0 else 1)
        (halfCoordinates i (if (x i : ℝ) ≤ 1 / 2 then 0 else 1) x) := by
  classical
  have hi : stretch i 1 x i = x i := by simp [stretch]
  by_cases h : (x i : ℝ) ≤ 1 / 2
  · simp only [GenLoop.transAt, GenLoop.coe_copy, hi, ite_eq_left h]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [Function.update, halfCoordinates]
    · simp [Function.update, stretch, halfCoordinates, hj]
      congr 1
      ring
  · simp only [GenLoop.transAt, GenLoop.coe_copy, hi, ite_eq_right h]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [Function.update, halfCoordinates]
    · simp [Function.update, stretch, halfCoordinates, hj]
      congr 1
      ring

private theorem offset_separated {q : ℕ} (i : Fin q) {L : ℝ} {s t : Fin 2}
    {x y : Euclidean q} (hx : |x i| < L) (hy : |y i| < L)
    (he : x + offset i L s = y + offset i L t) : s = t := by
  have h := congrFun he i
  change x i + offset i L s i = y i + offset i L t i at h
  have ⟨hxl, hxu⟩ := abs_lt.mp hx
  have ⟨hyl, hyu⟩ := abs_lt.mp hy
  fin_cases s <;> fin_cases t <;> simp [offset] at h ⊢ <;> linarith

private theorem side_of_support {q : ℕ} (i : Fin q) {L : ℝ} (hL : 0 < L)
    (s : Fin 2) (x : Fin q → I) (a : Euclidean q) (ha : |a i| < L)
    (he : cubePoint (2 * L) x = a + offset i L s) :
    s = (if (x i : ℝ) ≤ 1 / 2 then 0 else 1) := by
  have h := congrFun he i
  change 2 * L * (2 * (x i : ℝ) - 1) = a i + offset i L s i at h
  have ⟨hl, hu⟩ := abs_lt.mp ha
  fin_cases s
  · simp [offset] at h
    have hsign : 2 * (x i : ℝ) - 1 ≤ 0 := by
      by_contra! hpos
      linarith [mul_pos (show 0 < 2 * L by positivity) hpos]
    rw [ite_eq_left (show (x i : ℝ) ≤ 1 / 2 by linarith)]
    rfl
  · simp [offset] at h
    have hsign : 0 < 2 * (x i : ℝ) - 1 := by
      by_contra! hneg
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * L by positivity) hneg]
    rw [ite_eq_right (show ¬ (x i : ℝ) ≤ 1 / 2 by linarith)]
    rfl

private theorem offset_inside {q : ℕ} (i : Fin q) {L : ℝ} (hL : 0 < L)
    (s : Fin 2) (a : Euclidean q) (ha : ∀ j, |a j| < L) (j : Fin q) :
    |(a + offset i L s) j| < 2 * L := by
  have hv : |offset i L s j| ≤ L := by
    by_cases h : j = i <;> by_cases hs : s = 0 <;>
      simp [offset, h, hs, abs_of_pos hL, hL.le]
  exact (abs_add_le (a j) (offset i L s j)).trans_lt (by linarith [ha j])

open private gauss inclusionNormalMap tube from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed

private def translatedNormal {E H : Embedded d n} (p : E.carrier → H.carrier)
    (hn : ∀ x, JointGeometry.Smooth.normalFiber H.manifold Subtype.val (p x) =
      JointGeometry.Smooth.normalFiber E.manifold Subtype.val x)
    (z : NormalTotal E.manifold Subtype.val) : NormalTotal H.manifold Subtype.val :=
  ⟨(p z.val.1, z.val.2), by
    change z.val.2 ∈ JointGeometry.Smooth.normalFiber H.manifold Subtype.val (p z.val.1)
    rw [hn]
    exact z.property⟩

private theorem translatedNormal_addition {E H : Embedded d n} (p : E.carrier → H.carrier)
    (hn : ∀ x, JointGeometry.Smooth.normalFiber H.manifold Subtype.val (p x) =
      JointGeometry.Smooth.normalFiber E.manifold Subtype.val x)
    (v : Euclidean (d + n)) (hp : ∀ x, (p x).val = x.val + v)
    (z : NormalTotal E.manifold Subtype.val) :
    normalAddition H.manifold Subtype.val (translatedNormal p hn z) =
      normalAddition E.manifold Subtype.val z + v := by
  change (p z.val.1).val + z.val.2 = (z.val.1.val + z.val.2) + v
  rw [hp]
  abel

private theorem pieceCollapse {A : Fin 2 → Embedded d n} {H : Embedded d n}
    (p : ∀ s, (A s).carrier → H.carrier) (hsurj : ∀ x : H.carrier, ∃ s y, p s y = x)
    (i : Fin (d + n)) (L : ℝ) (hL : 0 < L) (r : ℝ)
    (hp : ∀ s x, (p s x).val = x.val + offset i L s)
    (hn : ∀ s x, JointGeometry.Smooth.normalFiber H.manifold Subtype.val (p s x) =
      JointGeometry.Smooth.normalFiber (A s).manifold Subtype.val x)
    (U : ∀ s, Placement (A s)) (V : Placement H)
    (hU : ∀ s, (U s).extent = L ∧ (U s).radius = r)
    (hV : V.extent = 2 * L ∧ V.radius = r)
    (f : Fin 2 → CubicalLoop (d + n) (thomStage n))
    (g : CubicalLoop (d + n) (thomStage n))
    (hf : ∀ s, IsCollapse (U s) (inclusionNormalMap (gauss (A s))) (f s))
    (hg : IsCollapse V (inclusionNormalMap (gauss H)) g) :
    GenLoop.Homotopic (GenLoop.transAt i (f 0) (f 1)) g := by
  apply homotopic_stretch
  intro x
  rw [juxtaposition_stretch]
  let s : Fin 2 := if (x i : ℝ) ≤ 1 / 2 then 0 else 1
  let y := halfCoordinates i s x
  change g x = f s y
  by_cases hz : ∃ z : NormalTotal H.manifold Subtype.val,
      squaredLength z.val.2 < V.radius ^ 2 ∧
      cubePoint V.extent x = normalAddition H.manifold Subtype.val z
  · obtain ⟨z, hz, he⟩ := hz
    obtain ⟨t, a, ha⟩ := hsurj z.val.1
    let w : NormalTotal (A t).manifold Subtype.val :=
      ⟨(a, z.val.2), by
        change z.val.2 ∈ JointGeometry.Smooth.normalFiber (A t).manifold Subtype.val a
        rw [← hn, ha]
        exact z.property⟩
    have hzw : translatedNormal (p t) (hn t) w = z := Subtype.ext (Prod.ext ha rfl)
    have hw : squaredLength w.val.2 < (U t).radius ^ 2 := by
      simpa only [(hU t).2, hV.2] using hz
    have hbound (j) : |normalAddition (A t).manifold Subtype.val w j| < L :=
      (hU t).1 ▸ (U t).inside w hw.le j
    rw [← hzw, translatedNormal_addition _ _ _ (hp t), hV.1] at he
    have hside : t = s := side_of_support i hL t x _ (hbound i) he
    have hy : cubePoint (U t).extent (halfCoordinates i t x) =
        normalAddition (A t).manifold Subtype.val w := by
      rw [(hU t).1]
      exact (cubePoint_half i t hL x _ hbound).mpr he
    obtain ⟨a', hap, hav, hfa⟩ := (hf t).1 _ w hw.le hy
    have he' : cubePoint V.extent x = normalAddition H.manifold Subtype.val z := by
      rw [← hzw, translatedNormal_addition _ _ _ (hp t), hV.1]
      exact he
    obtain ⟨b', hbp, hbv, hgb⟩ := hg.1 x z hz.le he'
    have hG : (gauss H).toContinuousMap z.val.1 = (gauss (A t)).toContinuousMap a := by
      apply projector_ext_of_plane
      rw [(gauss H).plane_eq, (gauss (A t)).plane_eq, ← ha, hn]
    have hp' : a' = b' := by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rw [hap, hbp]
        exact hG.symm
      · rw [hav, hbv, (hU t).2, hV.2]
        change r⁻¹ • (((gauss (A t)).toContinuousMap a).val *ᵥ z.val.2) =
          r⁻¹ • (((gauss H).toContinuousMap z.val.1).val *ᵥ z.val.2)
        rw [hG]
    rw [hgb, ← hp', ← hfa]
    subst t
    rfl
  · rw [hg.2 x hz]
    symm
    apply (hf s).2
    rintro ⟨w, hw, he⟩
    have hbound (j) : |normalAddition (A s).manifold Subtype.val w j| < L :=
      (hU s).1 ▸ (U s).inside w hw.le j
    apply hz
    refine ⟨translatedNormal (p s) (hn s) w, ?_, ?_⟩
    · change squaredLength w.val.2 < V.radius ^ 2
      simpa only [(hU s).2, hV.2] using hw
    · rw [translatedNormal_addition _ _ _ (hp s), hV.1]
      apply (cubePoint_half i s hL x _ hbound).mp
      exact (hU s).1 ▸ he


private def pair (E F : Embedded d n) : Fin 2 → Embedded d n :=
  Fin.cases E (fun _ => F)

private def pairDiffeomorph (E F : Embedded d n) :
    (disjointUnion (onePiece E.manifold) (onePiece F.manifold)).Diffeomorph
      (ordinaryPieces (fun s => (pair E F s).manifold)) := by
  refine relabelDiffeomorph (Equiv.refl (Fin 2)) ?_
  intro i
  change Fin 2 at i
  fin_cases i <;> rfl

private theorem juxtaposedUnion (E F : Embedded d n) (i : Fin (d + n)) :
    ∃ (H : Embedded d n) (f g h : CubicalLoop (d + n) (thomStage n)),
      IsRealization H (disjointUnion (onePiece E.manifold) (onePiece F.manifold)) ∧
      IsEmbeddedCollapse E f ∧ IsEmbeddedCollapse F g ∧ IsEmbeddedCollapse H h ∧
      GenLoop.Homotopic (GenLoop.transAt i f g) h := by
  let A := pair E F
  let U₀ (s : Fin 2) : Placement (A s) := (Closed.placementExists (A s)).some
  let L := max (U₀ 0).extent (U₀ 1).extent
  have hL : 0 < L := (U₀ 0).extent_pos.trans_le (le_max_left _ _)
  have hLu (s : Fin 2) : (U₀ s).extent ≤ L := by
    fin_cases s
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hbase (s : Fin 2) (x : (A s).carrier) (j : Fin (d + n)) : |x.val j| < L := by
    let z : NormalTotal (A s).manifold Subtype.val := ⟨(x, 0), Submodule.zero_mem _⟩
    have hz : squaredLength z.val.2 ≤ (U₀ s).radius ^ 2 := by
      change squaredLength (0 : Euclidean (d + n)) ≤ _
      simpa [squaredLength] using sq_nonneg (U₀ s).radius
    have h := ((U₀ s).inside z hz j).trans_le (hLu s)
    change |(x.val + 0) j| < L at h
    simpa using h
  obtain ⟨H, p, ⟨e⟩, hsurj, hp, hn⟩ := translatedUnion A E (offset i L)
    (fun s t x y he => offset_separated i (hbase s x i) (hbase t y i) he)
  let r := min (min (U₀ 0).radius (U₀ 1).radius) (tube H).radius / 2
  have hr₀ : 0 < min (min (U₀ 0).radius (U₀ 1).radius) (tube H).radius :=
    lt_min (lt_min (U₀ 0).radius_pos (U₀ 1).radius_pos) (tube H).positive
  have hr : 0 < r := half_pos hr₀
  have hrH : r < (tube H).radius := (half_lt_self hr₀).trans_le (min_le_right _ _)
  have hrU (s : Fin 2) : r ≤ (U₀ s).radius := by
    apply (half_lt_self hr₀).le.trans ((min_le_left _ _).trans ?_)
    fin_cases s
    · exact min_le_left _ _
    · exact min_le_right _ _
  let U (s : Fin 2) : Placement (A s) :=
    ⟨(U₀ s).tube, r, hr, (hrU s).trans_lt (U₀ s).radius_lt, L, hL, fun z hz j =>
      ((U₀ s).inside z (hz.trans (pow_le_pow_left₀ hr.le (hrU s) 2)) j).trans_le (hLu s)⟩
  let V : Placement H := ⟨tube H, r, hr, hrH, 2 * L, by positivity, by
    intro z hz j
    obtain ⟨s, x, hx⟩ := hsurj z.val.1
    let w : NormalTotal (A s).manifold Subtype.val :=
      ⟨(x, z.val.2), by
        change z.val.2 ∈ JointGeometry.Smooth.normalFiber (A s).manifold Subtype.val x
        rw [← hn, hx]
        exact z.property⟩
    have he : translatedNormal (p s) (hn s) w = z := Subtype.ext (Prod.ext hx rfl)
    rw [← he, translatedNormal_addition _ _ _ (hp s)]
    exact offset_inside i hL s _ (fun k => (U s).inside w hz k) j⟩
  choose f hf using fun s => Closed.collapseExists (U s) (inclusionNormalMap (gauss (A s)))
  obtain ⟨h, hh⟩ := Closed.collapseExists V (inclusionNormalMap (gauss H))
  refine ⟨H, f 0, f 1, h, ⟨finiteDiffeomorph_trans (pairDiffeomorph E F) e⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨gauss (A 0), U 0, d + n, inclusionNormalMap (gauss (A 0)), hf 0⟩
  · exact ⟨gauss (A 1), U 1, d + n, inclusionNormalMap (gauss (A 1)), hf 1⟩
  · exact ⟨gauss H, V, d + n, inclusionNormalMap (gauss H), hh⟩
  · exact pieceCollapse p hsurj i L hL r hp hn U V (fun _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ f h hf hh

open private disjointUnionDiffeomorph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

/-- Placing the stabilized components in opposite halves of a cube identifies
the collapse of their union with the pinching operation on cubical loops. -/
theorem additivity_of_bordismInvariance : Specs.additivity_of_bordismInvarianceType := by
  intro hbord d n m k maps hmaps hn hm hk E F H hH f g h hf hg hh
  let N := max n m
  have hnN : n ≤ N := le_max_left _ _
  have hmN : m ≤ N := le_max_right _ _
  have hN := hn.trans hnN
  obtain ⟨E', e, f', hf', hfe, _⟩ := Closed.stabilizeTo maps hmaps hn hnN E f hf
  obtain ⟨F', e', g', hg', hge, _⟩ := Closed.stabilizeTo maps hmaps hm hmN F g hg
  have hq : 0 < d + N := by
    have ht := tail_degree (d : ℤ) (N - tailStart (d : ℤ))
    omega
  let i : Fin (d + N) := ⟨0, hq⟩
  obtain ⟨H', a, b, c, ⟨eH'⟩, ha, hb, hc, habc⟩ := juxtaposedUnion E' F' i
  obtain ⟨eH⟩ := hH
  let eU := disjointUnionDiffeomorph (onePieceDiffeomorph e) (onePieceDiffeomorph e')
  let eHH' := finiteDiffeomorph_trans (finiteDiffeomorph_symm eH)
    (finiteDiffeomorph_trans eU eH')
  have hcomp := hbord maps hmaps hk hN (cylinderComparison H H' eHH') hh hc
  calc
    stableClass maps hk h = stableClass maps hN c := hcomp
    _ = stableClass maps hN (GenLoop.transAt i a b) :=
      (Closed.stableClass_of_homotopic maps hN habc).symm
    _ = stableClass maps hN a + stableClass maps hN b :=
      stableClass_juxtaposition maps hN i a b
    _ = stableClass maps hn f + stableClass maps hm g := by
      rw [Closed.stableClass_of_homotopic maps hN (Closed.tubeAndNormalIndependence ha hf'), hfe,
        Closed.stableClass_of_homotopic maps hN (Closed.tubeAndNormalIndependence hb hg'), hge]

end
end JointGeometry.PTCollapse.DisjointSum

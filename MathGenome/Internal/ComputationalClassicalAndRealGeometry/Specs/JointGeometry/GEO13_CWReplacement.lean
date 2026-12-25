import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpaceCofibers
import Mathlib.Topology.CompactOpen
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.Whitehead

noncomputable section

open CategoryTheory
open scoped unitInterval
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs

universe u

namespace JointGeometry.CWReplacement.Specs

/-- The compact-open based loop space. Its compact tests also compute those
of its compactly generated refinement. -/
abbrev loops (X : BasedSpace.{u}) : BasedSpace.{u} :=
  based (Path X.point X.point) (Path.refl X.point)

abbrev asPath {X : BasedSpace.{u}} (x : loops X) : Path X.point X.point := x

theorem loop_ext {X : BasedSpace.{u}} {x y : loops X}
    (h : ∀ t, asPath x t = asPath y t) : x = y :=
  Path.ext (funext h)

/-- The compact-open adjoint of a map out of a reduced suspension. -/
def adjoint {X Y : BasedSpace.{u}} (f : BasedMap (suspension X) Y) :
    BasedMap X (loops Y) where
  hom :=
    let a : C(X × I, Y) :=
      ⟨fun p => f (suspMk X p.2 p.1),
        f.hom.continuous.comp ((continuous_suspMk X).comp continuous_swap)⟩
    ⟨fun x => ⟨a.curry x,
        (congrArg f (suspMk_eq_point (Or.inl rfl))).trans f.point_eq,
        (congrArg f (suspMk_eq_point (Or.inr (Or.inl rfl)))).trans f.point_eq⟩,
      continuous_induced_rng.mpr a.curry.continuous⟩
  point_eq := by
    apply loop_ext
    intro t
    exact (congrArg f (suspMk_eq_point (Or.inr (Or.inr rfl)))).trans f.point_eq

/-- Apply the loop-space construction after advancing one level. -/
def loopShift (E : Spectrum.{u}) : Spectrum.{u} where
  stage n := loops (E.stage (n + 1))
  structureMap n := suspDesc
    ⟨fun p => ⟨⟨fun s => E.structureMap (n + 1)
        (suspMk (E.stage (n + 1)) s (asPath p.2 p.1)), by
          exact (E.structureMap (n + 1)).hom.continuous.comp
            ((continuous_suspMk _).comp (continuous_id.prodMk continuous_const))⟩,
      (congrArg (E.structureMap (n + 1)) (suspMk_eq_point (Or.inl rfl))).trans
        (E.structureMap (n + 1)).point_eq,
      (congrArg (E.structureMap (n + 1)) (suspMk_eq_point (Or.inr (Or.inl rfl)))).trans
        (E.structureMap (n + 1)).point_eq⟩,
      by
        apply continuous_induced_rng.mpr
        let a : C((I × loops (E.stage (n + 1))) × I, E.stage (n + 2)) :=
          ⟨fun p => E.structureMap (n + 1) (suspMk (E.stage (n + 1)) p.2 (asPath p.1.2 p.1.1)),
            (E.structureMap (n + 1)).hom.continuous.comp
              ((continuous_suspMk _).comp (continuous_snd.prodMk
                ((show Continuous (fun q : Path (E.stage (n + 1)).point
                    (E.stage (n + 1)).point × I => q.1 q.2) from continuous_eval).comp
                  ((continuous_snd.prodMk continuous_fst).comp continuous_fst))))⟩
        exact a.curry.continuous⟩
    (by
      rintro ⟨t, x⟩ h
      have hxt : asPath x t = (E.stage (n + 1)).point := by
        rcases h with ht | ht | hx
        · change t = 0 at ht
          exact ht.symm ▸ (asPath x).source
        · change t = 1 at ht
          exact ht.symm ▸ (asPath x).target
        · change x = (loops (E.stage (n + 1))).point at hx
          exact congrArg (fun p : loops _ => asPath p t) hx
      apply loop_ext
      intro s
      exact (congrArg (E.structureMap (n + 1))
        (suspMk_eq_point (Or.inr (Or.inr hxt)))).trans (E.structureMap (n + 1)).point_eq)

def loopShiftUnit (E : Spectrum.{u}) : E ⟶ loopShift E where
  level n := adjoint (E.structureMap n)
  commute _ _ _ := loop_ext fun _ => rfl

def loopTower (E : Spectrum.{u}) : ℕ → Spectrum.{u}
  | 0 => E
  | k + 1 => loopShift (loopTower E k)

def towerStages (E : Spectrum.{u}) (n : ℕ) (k : ℕ) : BasedSpace.{u} :=
  (loopTower E k).stage n

def towerStep (E : Spectrum.{u}) (n k : ℕ) :
    BasedMap (towerStages E n k) (towerStages E n (k + 1)) :=
  (loopShiftUnit (loopTower E k)).level n

abbrev CylinderSum (Z : ℕ → BasedSpace.{u}) := Σ k : ℕ, I × Z k

/-- Glue the top of each cylinder to the next bottom and contract the
entire ray of distinguished points. -/
inductive TelescopeRel (Z : ℕ → BasedSpace.{u})
    (a : ∀ k, BasedMap (Z k) (Z (k + 1))) : CylinderSum Z → CylinderSum Z → Prop
  | seam (k : ℕ) (x : Z k) : TelescopeRel Z a ⟨k, 1, x⟩ ⟨k + 1, 0, a k x⟩
  | ray (k : ℕ) (s : I) : TelescopeRel Z a ⟨k, s, (Z k).point⟩ ⟨0, 0, (Z 0).point⟩

def rawTelescope (Z : ℕ → BasedSpace.{u})
    (a : ∀ k, BasedMap (Z k) (Z (k + 1))) : BasedSpace.{u} :=
  based (Quot (TelescopeRel Z a)) (Quot.mk _ ⟨0, 0, (Z 0).point⟩)

/-- The reduced telescope equipped with the compactly generated topology. -/
def telescope (Z : ℕ → BasedSpace.{u})
    (a : ∀ k, BasedMap (Z k) (Z (k + 1))) : BasedSpace.{u} :=
  @based (rawTelescope Z a) (TopologicalSpace.compactlyGenerated.{u} (rawTelescope Z a))
    (rawTelescope Z a).point

def telescopeMk {Z : ℕ → BasedSpace.{u}}
    (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (k : ℕ) (s : I) (x : Z k) : telescope Z a :=
  Quot.mk _ ⟨k, s, x⟩

def omegaStage (E : Spectrum.{u}) (n : ℕ) : BasedSpace.{u} :=
  telescope (towerStages E n) (towerStep E n)

def IsOmegaSpectrum (E : Spectrum.{u}) : Prop :=
  ∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (adjoint (E.structureMap n)).hom

/-- The structure maps are inclusions of CW subcomplexes in the chosen
cell structures, up to a homeomorphism of the suspended source. -/
def HasCWStructure (E : Spectrum.{u}) : Prop :=
  ∃ X : ℕ → BasedCW.{u}, ∃ e : ∀ n, (X n).toBasedSpace ≃ₜ E.stage n,
    (∀ n, e n (X n).point = (E.stage n).point) ∧
    (∀ n, ∃ A : BasedPair (X (n + 1)), ∃ h : suspension (E.stage n) ≃ₜ subspace A,
      ∀ x, E.structureMap n x = e (n + 1) (h x).val) ∧
    ∀ (n m : ℕ) (t : I) (x : (X n).toBasedSpace), x ∈ skeleton (X n) m →
      (e (n + 1)).symm (E.structureMap n (suspMk _ t (e n x))) ∈
        skeleton (X (n + 1)) (m + 1)

namespace Expected

def cwReplacement : Prop :=
  ∀ E : ConvenientSpectrum.{u}, ∃ C : ConvenientSpectrum.{u}, ∃ f : C ⟶ E,
    HasCWStructure C.obj ∧
    (∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (f.hom.level n).hom) ∧
    convenientStableEquivalence f

def telescopeSpectrification : Prop :=
  ∃ Q : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}, ∃ η : 𝟭 _ ⟶ Q,
    ∀ E, ∃ e : ∀ n, (Q.obj E).obj.stage n ≃ₜ omegaStage E.obj n,
      (∀ n, e n ((Q.obj E).obj.stage n).point = (omegaStage E.obj n).point) ∧
      (∀ n x, e n ((η.app E).hom.level n x) = telescopeMk (towerStep E.obj n) 0 0 x) ∧
      (∀ n k (s t : I) (x : towerStages E.obj n k),
        e (n + 1) ((Q.obj E).obj.structureMap n
          (suspMk _ t ((e n).symm (telescopeMk (towerStep E.obj n) k s x)))) =
          telescopeMk (towerStep E.obj (n + 1)) k s
            ((loopTower E.obj k).structureMap n (suspMk _ t x))) ∧
      IsOmegaSpectrum (Q.obj E).obj ∧ convenientStableEquivalence (η.app E)

end Expected
end JointGeometry.CWReplacement.Specs

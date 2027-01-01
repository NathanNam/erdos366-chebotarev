import SK1162Actual
import SK903End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset WindowPrice Profile Erdos366.Chain
attribute [local instance] Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxRecDepth 80000
set_option maxHeartbeats 10000000

/-- Spectral 3215–35. In lattice coordinates take each component
modulo the same positive modulus in the given limit system. -/
structure Exact1162 (T : Test1162 E) where
  rank : ℕ
  c : Cut
  h : ℝ
  x : T.X → Fin rank → ℤ
  typed : (env1162 T).Typed c.I x

/-- 3162–76. Divide sites and tops by t, multiply frequencies by t,
leave the numerator of the 1/r term alone, and report in original units. -/
def reported1162 {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ)
    (T : Test1162 E) (X : List (Exact1162 T)) (a : ℝ) (δ : Fin T.m → ℝ) (g : Factor) : ℝ :=
  let body : Read L.series (fun _ => env1162 T) :=
    (T.body.map fun t => (Read.tap (g.val⁻¹ • (t.1 - up a)) (Y := fun _ => T.X)
      (fun _ => t.2) : Read L.series (fun _ => env1162 T))).toFinset.sup id
  let taps : Read L.series (fun _ => env1162 T) :=
    (T.taps.map fun t => ((Probe.mask (I := t.c.I) (X := fun _ => t.Y)
      t.c.J 0 (up (max 0 ((t.h - a)/g.val)))).read (fun _ => t.f) :
      Read L.series (fun _ => env1162 T))).toFinset.sup id
  let lattice : Read L.series (fun _ => env1162 T) :=
    (X.map fun y => ((Probe.mask (I := y.c.I)
      (X := fun j => Fin y.rank → ZMod (SectorTap.seq L.U j))
      y.c.J 0 (up (max 0 ((y.h-a)/g.val)))).read
        (fun _j x i => (y.x x i : ZMod (SectorTap.seq L.U _j))) :
      Read L.series (fun _ => env1162 T))).toFinset.sup id
  let windows : Read L.series (fun _ => env1162 T) :=
    univ.sup fun i => (T.w i).read L ((T.band i).scale g.val g.property) ((T.h i - a)/g.val)
      ((T.w i).slope v κ + δ i)
  g.val * Asymptotic.st (body ⊔ taps ⊔ lattice ⊔ windows).cost

/-- Two independent keys refine the weak endpoint orders. -/
structure Block1162 (T : Test1162 E) where
  m : ℕ
  pos : 0 < m
  col : Fin m → Fin T.m
  sector : Sector
  full : ∀ i, full1162 T (col i) ∧ (T.w (col i)).cut.I = sector
  μ : InfinitePlace E → Fin m → ℂ
  link : InfinitePlace E → Link Unit (Fin m)
  left : InfinitePlace E → Fin m → ℝ
  inj : ∀ v, Function.Injective (left v)
  lo : ∀ v i j, (T.band (col i)).lo < (T.band (col j)).lo → left v i < left v j
  hi : ∀ v i j, (T.band (col i)).hi < (T.band (col j)).hi →
    (link v).l i < (link v).l j
  lower : ∀ v s i, (link v).L s i ≠ 0 → left v i ≤ left v s
  diag : ∀ v i, 0 < ((link v).L i i).re ∧ ((link v).L i i).im = 0 ∧
    0 < ((link v).U i i).re ∧ ((link v).U i i).im = 0

def price510 (T : Test1162 E) (A : Block1162 T) (κ : ℝ)
    (v : InfinitePlace E) (φ : E →+* ℂ) :=
  let p := fun i => κ / (T.band (A.col i)).lo
  let q := fun i => κ / (T.band (A.col i)).hi
  A.sector.mass * (charge746 (A.link v)
    (fun a i => φ (arg1162 T (A.col i) a) - A.μ v i) + tax807 p q (A.link v))

structure Modes1162 (T : Test1162 E) (φ : InfinitePlace E → (E →+* ℂ)) where
  k : ℕ
  block : Fin k → Block1162 T
  disjoint : Function.Injective (fun z : Σ a, Fin (block a).m => (block z.1).col z.2)
  r : Fin T.m → Option (InfinitePlace E → ℝ)
  unchanged : ∀ a i, r ((block a).col i) = none
  legal : ∀ i, match r i with
    | none => full1162 T i
    | some V => ∀ v x, ‖φ v (arg1162 T i x)‖ ≤ Real.exp (V v)

def arch510 (T : Test1162 E) {σ : InfinitePlace E → (E →+* ℂ)}
    (Q : Modes1162 T σ) (κ : ℝ) (v : InfinitePlace E) : ℝ :=
  let used := Set.range (fun z : Σ a, Fin (Q.block a).m => (Q.block z.1).col z.2)
  (∑ i, if i ∈ used then 0 else κ *
    (match Q.r i with
    | none => modeM1162 T i (σ v)
    | some _ => (T.w i).cut.I.mass * Real.log 5 / (T.band i).lo)) +
    ∑ a, price510 T (Q.block a) κ v (σ v)

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {e : E →+* F} {S₀ : Gauss.System e}

/-- Spectral 5.10, cor:A5, lines 5146–61. At positive scale average
over the conditional population first. No terminal fee occurs. -/
def spectral510 (Z : Gauss.Zoom S₀) (v₀ : FinPlace E) : Prop :=
  ∀ (_ : IsGalois ℚ E) (_ : IsTotallyComplex E)
    (D : Set ℝ), D.Countable → Dense D →
  ∀ M : Mean Factor, (∀ f : Factor → ℝ, Mean.Bdd f →
    ∀ g : Factor, M (fun t => f (t*g)) = M f) →
  ∀ (κ : ℝ) (hk : 0 < κ) (V : Finset (FinPlace E))
    (T : Test1162 E) (X : List (Exact1162 T)), allowed1162 D T →
    (∀ y ∈ X, directions1162 D y.c.I ∧ directions1162 D y.c.J) →
    (∀ i x v, 1 < (v : FinPlace E).abv (arg1162 T i x) → v ∈ V) →
  ∀ (σ : InfinitePlace E → (E →+* ℂ)), (∀ v, InfinitePlace.mk (σ v) = v) →
  ∀ (Q : Modes1162 T σ), ∀ᶠ a : ℝ in atBot,
    let C := M (reported1162 (Z.coldLab v₀) T X a 0)
    let W := fun (v : FinPlace E) => M (fun t => Z.mean v κ (fun z =>
      reported1162 (Z.thermalLab hk z) T X a 0 t))
    let C' := fun (v : InfinitePlace E) => M (reported1162 (Z.coldLab v₀) T X a
      (fun i => match Q.r i with
        | some B => κ * B v
        | none => 0))
    (∑ v ∈ V, v.place.weight * (C - W v)) ≤
      ∑ v, (Place.inf v).weight * (C' v - C + arch510 T Q κ v)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Exact1162
#print axioms Erdos366.Skeleton.Neutral.reported1162
#print axioms Erdos366.Skeleton.Neutral.Block1162
#print axioms Erdos366.Skeleton.Neutral.price510
#print axioms Erdos366.Skeleton.Neutral.Modes1162
#print axioms Erdos366.Skeleton.Neutral.arch510
#print axioms Erdos366.Skeleton.Neutral.spectral510
